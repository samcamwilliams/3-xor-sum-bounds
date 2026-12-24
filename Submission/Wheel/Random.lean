/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Wheel.Defs
import Submission.Turn.Septs
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Wheel.Sites

private theorem uniform_sum {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (eval : A → B) (cost : B → ℚ)
    (shift : ∀ i j, ∃ e : Equiv.Perm A, ∀ a, eval a = i ↔ eval (e a) = j) :
    (∑ a, cost (eval a)) = ∑ _a : A, (∑ i, cost i) / (card B : ℚ) := by
  let fiber (i : B) (f : B → ℚ) := ∑ a, if eval a = i then f i else 0
  have same (i j : B) : fiber i cost = fiber j (fun _ => cost i) := by
    obtain ⟨e, he⟩ := shift i j
    exact Fintype.sum_equiv e _ _ fun a => by simp only [he a]
  have avg (i : B) : fiber i cost = (∑ _a : A, cost i) / (card B : ℚ) := by
    apply (eq_div_iff (by positivity : (card B : ℚ) ≠ 0)).2
    calc
      _ = ∑ _j : B, fiber i cost := by simp [mul_comm]
      _ = ∑ j, fiber j (fun _ => cost i) := Finset.sum_congr rfl fun j _ => same i j
      _ = _ := by unfold fiber; rw [Finset.sum_comm]; simp
  calc
    _ = ∑ i, fiber i cost := by unfold fiber; rw [Finset.sum_comm]; simp
    _ = ∑ i, (∑ _a : A, cost i) / (card B : ℚ) := Finset.sum_congr rfl fun i _ => avg i
    _ = _ := by simp only [Finset.sum_div]; rw [Finset.sum_comm]

variable {m : ℕ} {H : Type} [Fintype H] [AddCommGroup H]

private def fromCoeffs [Module (ZMod 7) H] (w : Fin m → H) : Septs m →+ H where
  toFun d := ∑ i, d i • w i
  map_zero' := by simp
  map_add' d e := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem random_linear (ht : ∀ x : H, (7 : ℕ) • x = 0) (cost : Septs m → H → ℚ) :
    ∃ L : Septs m →+ H, (∑ d, cost d (L d)) ≤
      ∑ d, if d = 0 then cost d 0 else (∑ x, cost d x) / (card H : ℚ) := by
  let _ := AddCommGroup.zmodModule ht
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  suffices h : (∑ w : Fin m → H, ∑ d, cost d (fromCoeffs w d)) =
      ∑ _w : Fin m → H, ∑ d, if d = 0 then cost d 0 else (∑ x, cost d x) / (card H : ℚ) by
    obtain ⟨w, _, hw⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h.le
    exact ⟨fromCoeffs w, hw⟩
  rw [Finset.sum_comm, Finset.sum_comm (f := fun (_ : Fin m → H) d =>
    if d = 0 then cost d 0 else (∑ x, cost d x) / (card H : ℚ))]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d = 0
  · simp [hd]
  simp only [if_neg hd]
  apply uniform_sum (fun w => fromCoeffs w d) (cost d)
  obtain ⟨k, hk⟩ : ∃ k, d k ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  intro x y
  let v : Fin m → H := fun i => if i = k then (d k)⁻¹ • (y - x) else 0
  refine ⟨Equiv.addRight v, fun w => ?_⟩
  have add : fromCoeffs (w + v) d = fromCoeffs w d + fromCoeffs v d := by
    simp only [fromCoeffs, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
  have val : fromCoeffs v d = y - x := by
    change (∑ i, d i • v i) = _
    rw [Finset.sum_eq_single k]
    · simp [v, smul_smul, mul_inv_cancel₀ hk]
    · intro i _ hi; simp [v, hi]
    · simp
  change _ ↔ fromCoeffs (w + v) d = y
  rw [add, val, ← add_sub_assoc, sub_eq_iff_eq_add, add_comm y, add_left_inj]

theorem random_frames {T F : Type} [Fintype T] [Fintype F] [Nonempty F]
    (cost : T → T → F → F → ℚ) :
    ∃ R : T → F, (∑ t, ∑ u, cost t u (R t) (R u)) ≤
      ∑ t, ∑ u, if t = u then (∑ i, cost t u i i) / (card F : ℚ)
        else (∑ i, ∑ j, cost t u i j) / (card F : ℚ)^2 := by
  let bound (t u : T) := if t = u then (∑ i, cost t u i i) / (card F : ℚ)
    else (∑ i, ∑ j, cost t u i j) / (card F : ℚ)^2
  suffices h : (∑ R : T → F, ∑ t, ∑ u, cost t u (R t) (R u)) =
      ∑ _R : T → F, ∑ t, ∑ u, bound t u by
    obtain ⟨R, _, hR⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h.le
    exact ⟨R, hR⟩
  rw [Finset.sum_comm, Finset.sum_comm (f := fun (_ : T → F) t => ∑ u, bound t u)]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm, Finset.sum_comm (f := fun (_ : T → F) u => bound t u)]
  apply Finset.sum_congr rfl
  intro u _
  unfold bound
  split
  · subst u
    apply uniform_sum (fun R : T → F => R t) (fun i => cost t t i i)
    intro i j
    refine ⟨Equiv.piCongrRight (fun s => if s = t then Equiv.swap i j else Equiv.refl F), ?_⟩
    intro R
    simp [Equiv.piCongrRight, Equiv.swap_apply_eq_iff]
  · next htu =>
    have avg := uniform_sum (fun R : T → F => (R t, R u)) (fun p => cost t u p.1 p.2)
    simp only [Fintype.sum_prod_type, Fintype.card_prod, ← sq, Nat.cast_pow] at avg
    apply avg
    intro i j
    refine ⟨Equiv.piCongrRight (fun s => if s = t then Equiv.swap i.1 j.1
      else if s = u then Equiv.swap i.2 j.2 else Equiv.refl F), ?_⟩
    intro R
    simp [Equiv.piCongrRight, Ne.symm htu, Prod.ext_iff, Equiv.swap_apply_eq_iff]

end Boost.Wheel.Sites
