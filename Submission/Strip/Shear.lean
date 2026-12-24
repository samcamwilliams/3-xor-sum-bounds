/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Strip.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Boost.Strip
open Joint

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Shear

variable {p d c j : ℕ} [Fact p.Prime]

theorem event (M : Menu p 1 d) (G : Rows p j d) (x : Vec p d) (y : Vec p c)
    (hx : x ≠ 0) (weight : ℕ) :
    p * (∑ r, if push (step G (M.row r)) x = front (j+1) y then weight else 0) ≤
      2 * M.len * (if push G x = front j y then weight else 0) := by
  by_cases h : push G x = front j y
  · rw [if_pos h, ← sum_filter, sum_const, smul_eq_mul, ← mul_assoc]
    apply Nat.mul_le_mul_right
    have hli : LinearIndependent (ZMod p) (fun _ : Fin 1 => x) :=
      linearIndependent_unique_iff.mpr hx
    have hh := M.even 1 (by decide) _ hli (fun _ => front (j+1) y (Fin.last j))
    simp only [pow_one, forall_const] at hh
    refine le_trans (Nat.mul_le_mul_left p (card_le_card ?_)) hh
    intro r hr
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa only [push, step, Fin.snoc_last] using congrFun (mem_filter.mp hr).2 (Fin.last j)
  · have miss (r : Fin M.len) : push (step G (M.row r)) x ≠ front (j+1) y := by
      intro he
      apply h
      funext i
      simpa only [push, step, Fin.snoc_castSucc, front, Fin.val_castSucc] using congrFun he i.castSucc
    simp [miss]

variable {X : Type} [Fintype X] (w : X → ℕ) (a : X → Vec p d) (b : X → Vec p c)

theorem bound (G : Rows p j d) : assess w a b G ≤ ∑ x, w x := by
  unfold assess
  exact sum_le_sum fun x _ => by split <;> simp

def good (G : Rows p j d) (M : Menu p 1 d) (r : Fin M.len) :=
  p * assess w a b (step G (M.row r)) ≤ 2 * assess w a b G

theorem exists_good (G : Rows p j d) (M : Menu p 1 d) (ha : ∀ x, a x ≠ 0) :
    ∃ r, good w a b G M r := by
  have h : (∑ r, p * assess w a b (step G (M.row r))) ≤
      ∑ _r : Fin M.len, 2 * assess w a b G := by
    rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, ← mul_sum,
      ← mul_assoc, mul_comm M.len]
    unfold assess
    rw [sum_comm, mul_sum, mul_sum]
    exact sum_le_sum fun x _ => event M G (a x) (b x) (ha x) (w x)
  obtain ⟨r,_,hr⟩ := exists_le_of_sum_le ⟨⟨0,M.pos⟩, mem_univ _⟩ h
  exact ⟨r,hr⟩

def advance (G : Rows p j d) (M : Menu p 1 d) : Rows p (j+1) d :=
  step G (M.row (Search.select M.pos (good w a b G M)))

def rows (M : Menu p 1 d) : (j : ℕ) → Rows p j d
  | 0 => Fin.elim0
  | j+1 => advance w a b (rows M j) M

theorem rows_spec (M : Menu p 1 d) (ha : ∀ x, a x ≠ 0) :
    p ^ c * assess w a b (rows w a b M c) ≤ 2 ^ c * ∑ x, w x := by
  apply Search.geometric p 2 _ (fun j => assess w a b (rows w a b M j)) (bound w a b _)
  intro j
  exact Search.select_spec M.pos (f := good w a b (rows w a b M j) M) (exists_good w a b _ M ha)

end Shear

theorem shear : ShearGoal := by
  intro p inst I n d c time e X fint w a b ha sd fd sc fc ht pw score
  obtain ⟨M,ok⟩ := menu_exists p 1
  let R := fun i => Shear.rows (w i) (a i) (b i) (M (d i))
  refine ⟨fun i => R i (c i), ?_, fun i => Shear.rows_spec _ _ _ _ (ha i)⟩
  let state := fun i j => matrix (R i j)
  have init : Fast n e (fun i => state i 0) := Search.empty_matrix (fun i => R i 0)
  let u := (Sigma.fst : Idx c → I)
  let env := fun z : Idx c => (ext e c z).pair (state z.1 z.2.val)
  let idx := fun z : Idx c => z.2.val
  let G := fun z : Idx c => R z.1 (idx z)
  have hx : Fast (n ∘ u) env (ext e c) := Can.fst _ _
  have he : Fast (n ∘ u) env (e ∘ u) := Fast.fst hx
  have hg : MatrixOK (n ∘ u) (d ∘ u) env idx G := ⟨sc.index, Fast.snd hx, Can.snd _ _⟩
  have fd' : FastN (n ∘ u) env (d ∘ u) := Fast.comp hx (Fast.extend fd c)
  let len := fun z : Idx c => (M (d z.1)).len
  let f := fun z : Idx c => Shear.good (w z.1) (a z.1) (b z.1) (G z) (M (d z.1))
  let pick := fun z : Idx c => Search.select (M (d z.1)).pos (f z)
  obtain ⟨sl,fl,_⟩ := ok (sd.slow.comp u) fd'
  have hpick : Can (n ∘ u) env (time ∘ u) (fun z => .nat (pick z).val) := by
    apply Search.select_can f (fun z => (M (d z.1)).pos) fl sl (fun z => ht z.1)
    let v := (Sigma.fst : Idx len → Idx c)
    have hy : Fast (n ∘ u ∘ v) (ext env len) (env ∘ v) := Can.fst _ _
    have he' := Fast.extend he len
    have hg' := hg.pull v hy
    have row := Search.menu_row ok ((sd.slow.comp u).comp v) (Fast.extend fd' len)
      (fun z => z.2) (FastN.idx (n := n ∘ u))
    have hg'' := Search.append_row (fun z : Idx len => G z.1)
      (fun z => (M (d z.1.1)).row z.2) hg' row
    have hnew := score (u ∘ v) _ he' hg'' (fun z => z.1.2.isLt)
    have hold := score (u ∘ v) _ he' hg' (fun z => z.1.2.isLt.le)
    refine Search.scaled p 2 ?_ ?_ hnew hold
    · exact (pw.comp (u ∘ v)).mono fun _ => Shear.bound _ _ _ _
    · exact (pw.comp (u ∘ v)).mono fun _ => Shear.bound _ _ _ _
  have body : Can (n ∘ u) env (time ∘ u) (fun z => state z.1 (idx z+1)) := by
    apply Search.post (Search.join (Fast.any Can.id _) hpick)
    let env' := fun z => (env z).pair (.nat (pick z).val)
    have hy : Fast (n ∘ u) env' env := Can.fst _ _
    have hg' : MatrixOK (n ∘ u) (d ∘ u) env' idx G := hg.pull id hy
    have row := Search.menu_row ok (sd.slow.comp u) (Fast.comp hy fd') pick (Can.snd _ _)
    exact (Search.append_row G _ hg' row).fast
  exact (Can.iterBound (b := time) sc.poly fc state init ht body).mono (Within.mul sc.slow)

end Boost.Strip

#print axioms Boost.Strip.shear
