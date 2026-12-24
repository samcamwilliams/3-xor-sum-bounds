/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.Except
import Submission.Offset.Complete

noncomputable section
open scoped Classical
namespace Boost.Offset
open Tensor Finset

variable {K H C E : Type} [Fintype K] [Fintype H] [Fintype C] [Fintype E]
    [AddCommGroup K] [AddCommGroup H] [AddCommGroup C]
    {L cap B M T q r R : ℕ} (w : Fin L → K × H)

omit [Fintype K] [Fintype H] [Fintype C] in
theorem diagonal {m s : ℕ} (P : Plan (K × H) L m s) (D : Job (K × H) E C s)
    (a b : Wrd (K × H) s) (δ : Fin m → Wrd C s) (i : Fin m) (z : Wrd (K × Cube L) s) :
    dense w P D a b δ i z - correction w P D a b δ i z =
      D.count (leftAt w a z) (rightAt w P b i z) := by
  unfold dense correction
  rw [← sum_sub_distrib,sum_eq_single i]
  · simp [entry,hit,Job.count]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

variable [DecidableEq C] (h : Rates K H E C L cap B M T q r R)

include h in
theorem pick_bound {s : ℕ} (P : Plan (K × H) L (M ^ s) s) (D : Job (K × H) E C s)
    (a b : Wrd (K × H) s) :
    duelHits (planDuels cap w P D a b) (duelPick (planDuels cap w P D a b)) ≤ T ^ s := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Fintype.card_pos (α := C)) s)
  refine (duelPick_spec _).trans ((planDuels_mass cap w P D a b).trans ?_)
  rw [← sq]
  exact h.exceptions s

include h in
theorem work_bound {s : ℕ} (P : Plan (K × H) L (M ^ s) s) (D : Job (K × H) E C s)
    (a b : Wrd (K × H) s) (hl : load cap P.masks ≤ (M ^ s)^2 * B^s) :
    duelWork (planDuels cap w P D a b) ≤ T ^ s + T ^ s := by
  refine (planDuels_work cap w P D a b).trans ?_
  rw [← sq]
  exact Nat.add_le_add (h.first s) ((Nat.mul_le_mul_right _ hl).trans (h.second s))

include h in
theorem local_ok [Nonempty E] : LocalOK w E C cap B M T := by
  intro I n s e P D a b hs fs hp hd fa fb hl
  let m (i : I) := M ^ s i
  let t (i : I) := T ^ s i
  let duel (i : I) := planDuels cap w (P i) (D i) (a i) (b i)
  let δ (i : I) := duelPick (duel i)
  let tab (i : I) := Val.tab fun j => vec (δ i j)
  let env (i : I) := Val.pair (e i) (tab i)
  have pm : Poly n m := hs.pow M
  have fm : FastN n e m := FastN.pow (.const M) fs hs.slow
  have ww : Within n (fun i => duelWork (duel i)) t := by
    have hw := fun i => work_bound w h (P i) (D i) (a i) (b i) (hl i)
    obtain ⟨k,hk⟩ := (show Within n (t+t) t from
      .add (.of_le fun _ => le_rfl) (.of_le fun _ => le_rfl))
    exact ⟨k,fun i => (hw i).trans (hk i)⟩
  have choose : Can n e t tab :=
    (duelPick_ok duel hs fs pm fm (planDuels_ok cap w P D a b hs fs hp hd fa fb)).mono
      (Within.add (.of_le fun i => h.square (s i)) ww)
  have he : Fast n env e := Can.fst _ _
  have fd : ListOK n env (fun i j => vec (δ i j)) := by
    intro J p d u hen fu
    have ft : Fast (n ∘ p) d (tab ∘ p) := hen.snd
    exact Fast.get (f := fun j r => vec (δ (p j) r)) ft u fu (pm.comp p)
  have hp' : PlanOK n env P := hp.pull id he
  have hd' : JobOK n env D := hd.pull id he
  obtain ⟨d1,build1,h1⟩ := dense_ok (δ := δ) (t := t) w h.mm h.chunks h.color h.rp h.Rp hs
    (he.comp fs) pm (he.comp fm) hp' hd' (he.comp fa) (he.comp fb) fd
    (fun i => h.insert (s i)) (fun i => h.dense (s i))
  obtain ⟨d2,build2,h2⟩ := correction_ok cap w P D a b δ hs (he.comp fs) pm (he.comp fm) hp' hd'
    (he.comp fa) (he.comp fb) fd
  have corr : Can n env t d2 := by
    apply build2.mono
    refine Within.add (Within.add (.of_le fun i => ?_) ww)
      (.of_le fun i => pick_bound w h (P i) (D i) (a i) (b i))
    simpa only [sq] using h.square (s i)
  refine ⟨_,serial (keep choose) (parallel build1 corr),?_⟩
  intro J p d u z hen fu fz
  apply (FastZ.sub (h1 p u z hen.fst fu fz) (h2 p u z hen.snd fu fz)).congr
  intro j
  exact congrArg Val.num (diagonal w (P (p j)) (D (p j)) (a (p j)) (b (p j)) (δ (p j)) (u j) (z j))

end Boost.Offset
