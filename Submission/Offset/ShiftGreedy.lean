/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.ShiftGreedyRow

noncomputable section
open scoped Classical
namespace Boost.Offset
open Tensor

variable {C I : Type} [Fintype C] [AddCommGroup C] {n m s : I → ℕ} {e : I → Val}
    {R : ∀ i, Fin (m i) → Fin (m i) → Duel C (s i)}

namespace Greedy

omit [AddCommGroup C] in
private theorem table_update (pm : Poly n m) (fm : FastN n e m)
    {v : ∀ i, Fin (m i) → Wrd C (s i)} (fv : Fast n e (fun i => .tab fun j => vec (v i j)))
    {u : ∀ i, Fin (m i)} (fu : FastN n e (fun i => (u i).val))
    {w : ∀ i, Wrd C (s i)} (fw : FastV n e w) :
    Can n e m (fun i => .tab fun j => vec (Function.update (v i) (u i) (w i) j)) := by
  have old := Fast.get (len := m ∘ Sigma.fst) (f := fun z j => vec (v z.1 j))
    (Fast.extend fv m) (fun z => z.2) FastN.idx (pm.comp Sigma.fst)
  have eq := FastN.eq FastN.idx (Fast.extend fu m) pm.index
    ((pm.mono fun i => (u i).isLt.le).comp Sigma.fst)
  refine (Can.tabBound (b := fun _ => 1) pm fm _ (fun _ => Nat.one_pos)
    (Fast.any ((eq.ite (Fast.extend fw m) old).congr ?_) _)).le (by simp)
  intro z
  by_cases h : z.2 = u z.1
  · simp [h]
  · simp [h, show z.2.val ≠ (u z.1).val from mt Fin.ext h]

private theorem update_ok (hs : Short n s) (fs : FastN n e s) (pm : Poly n m) (fm : FastN n e m)
    (hR : DuelsOK n e R) {u : ∀ i, Fin (m i)} (fu : FastN n e (fun i => (u i).val))
    {v : ∀ i, Fin (m i) → Wrd C (s i)} (fv : Fast n e (fun i => .tab fun j => vec (v i j))) :
    Can n e (fun i => cost (R i) (u i)) (fun i => .tab fun j => vec (update (R i) (u i) (v i) j)) := by
  have picked := pick_ok false (fun i => score (R i) (u i) (v i)) hs fs
    (score_poly hR pm fu v) (score_ok hs fs pm fm hR fu fv)
  apply serial (keep picked)
  apply (table_update (u := u) (v := v) (w := fun i => pick false (score (R i) (u i) (v i)))
    pm (Fast.comp (Can.fst _ _) fm) (Fast.comp (Can.fst _ _) fv) (Fast.comp (Can.fst _ _) fu)
    (Can.snd _ _)).le
  intro i
  simp [cost, Finset.sum_add_distrib]

end Greedy

open Greedy in
theorem duelPick_ok (R : ∀ i, Fin (m i) → Fin (m i) → Duel C (s i))
    (hs : Short n s) (fs : FastN n e s) (pm : Poly n m) (fm : FastN n e m) (hR : DuelsOK n e R) :
    Can n e (fun i => m i ^ 2 + duelWork (R i)) (fun i => Val.tab fun j => vec (duelPick (R i) j)) := by
  let state (i : I) (k : ℕ) := Val.tab fun j => vec (run (R i) k j)
  let env (z : Idx m) := Val.pair (ext e m z) (state z.1 z.2.val)
  let time (z : Idx m) := cost (R z.1) z.2
  let budget (i : I) := m i ^ 2 + duelWork (R i)
  have bound : ∀ i, m i ≤ budget i := fun i => (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (Nat.le_add_right _ _)
  have init : Can n e m (fun i => state i 0) := by
    exact (Can.tabBound (b := fun _ => 1) pm fm (fun i j => vec (run (R i) 0 j))
      (fun _ => Nat.one_pos) (Fast.any (FastV.const (hs.comp Sigma.fst)
        (Fast.extend fs m) (0 : C)) _)).le (by simp)
  have body : Can (n ∘ Sigma.fst) env time (fun z => state z.1 (z.2.val + 1)) := by
    have he : Fast (n ∘ Sigma.fst) env (e ∘ Sigma.fst) := Fast.fst (Can.fst _ _)
    have fu : FastN (n ∘ Sigma.fst) env (fun z => z.2.val) := Fast.snd (Can.fst _ _)
    apply (update_ok (u := fun z => z.2) (v := fun z => run (R z.1) z.2.val)
      (hs.comp Sigma.fst) (pullFast Sigma.fst he fs) (pm.comp Sigma.fst)
      (pullFast Sigma.fst he fm) (duels_pull hR Sigma.fst he) fu (Can.snd _ _)).congr
    intro z
    unfold state
    rw [run_succ]
    rfl
  have start := (Can.pair (Fast.pair Can.id fm) init).le (s := budget) (by simpa using bound)
  apply serial start
  have loop := Can.iter (e := e) pm state time body
  have htime : (fun i => ∑ j : Fin (m i), (time ⟨i,j⟩ + 1)) = budget + m := by
    funext i
    simp only [time, Finset.sum_add_distrib, cost_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, Pi.add_apply, budget]
  rw [htime] at loop
  exact loop.mono (.add (.of_le fun _ => le_rfl) (.of_le bound))

end Boost.Offset
