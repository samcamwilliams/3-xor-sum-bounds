/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.AddRank
import Mathlib.Algebra.Field.ZMod

noncomputable section
open scoped Classical
namespace Boost.Paint

private def sevenDot {h : ℕ} (i x : Fin h → ZMod 7) : ZMod 7 :=
  ∑ j, i j * x j

private def sevenKernel (a : ZMod 7) : ℤ := (if a = 0 then 7 else 0) - 1

private theorem sevenCancel {h : ℕ} (w : Fin h → ZMod 7) (hw : w ≠ 0) :
    (∑ i, sevenKernel (sevenDot i w)) = 0 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! he
    exact hw (funext he)
  have shift (t : ZMod 7) : (∑ i, sevenKernel (sevenDot i w + t)) =
      ∑ i, sevenKernel (sevenDot i w) := by
    let d : Fin h → ZMod 7 := fun k => if k = j then t / w j else 0
    have hd (i : Fin h → ZMod 7) : sevenDot (i + d) w = sevenDot i w + t := by
      simp [sevenDot, d, add_mul, Finset.sum_add_distrib, ite_mul, div_mul_cancel₀ _ hj]
    simp_rw [← hd]
    exact Equiv.sum_comp (Equiv.addRight d) (fun i => sevenKernel (sevenDot i w))
  have zero (a : ZMod 7) : (∑ t, sevenKernel (a + t)) = 0 := by
    rw [show (∑ t, sevenKernel (a + t)) = ∑ t, sevenKernel t from
      Equiv.sum_comp (Equiv.addLeft a) sevenKernel]
    simp [sevenKernel, Finset.sum_sub_distrib, ZMod.card]
  have eqn := calc
    (∑ _ : ZMod 7, ∑ i, sevenKernel (sevenDot i w)) =
        ∑ t : ZMod 7, ∑ i, sevenKernel (sevenDot i w + t) := by simp_rw [shift]
    _ = 0 := by rw [Finset.sum_comm]; simp [zero]
  simpa [ZMod.card] using eqn

private theorem sevenOrthogonal {h : ℕ} (x y z : Fin h → ZMod 7) :
    (∑ i, sevenKernel (sevenDot i x + sevenDot i y - sevenDot i z)) =
      ((6 * 7 ^ h : ℕ) : ℤ) * (if x + y = z then 1 else 0) := by
  have linear (i : Fin h → ZMod 7) :
      sevenDot i x + sevenDot i y - sevenDot i z = sevenDot i (x + y - z) := by
    simp [sevenDot, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [linear]
  by_cases he : x + y = z
  · simp [he, sevenKernel, sevenDot, ZMod.card, mul_comm]
  · rw [sevenCancel _ (sub_ne_zero.mpr he), if_neg he, mul_zero]

theorem sevenRank (h : ℕ) :
    Boost.Offset.Cheap (fun x y z : Fin h → ZMod 7 => if x + y = z then 1 else 0)
      (7 ^ h * 128) := by
  let I := (ZMod 7 × ZMod 7) ⊕ Fin 79
  let e : Fin (7 ^ h * 128) ≃ ((Fin h → ZMod 7) × I) :=
    (Fintype.equivFinOfCardEq (by simp [I, ZMod.card])).symm
  let a (i : Fin h → ZMod 7) (x : Fin h → ZMod 7) : I → ℤ :=
    Sum.elim (fun p => if p.1 = sevenDot i x then 1 else 0) (fun _ => 0)
  let b (i : Fin h → ZMod 7) (y : Fin h → ZMod 7) : I → ℤ :=
    Sum.elim (fun p => if p.2 = sevenDot i y then 1 else 0) (fun _ => 0)
  let c (i : Fin h → ZMod 7) (z : Fin h → ZMod 7) : I → ℤ :=
    Sum.elim (fun p => sevenKernel (p.1 + p.2 - sevenDot i z)) (fun _ => 0)
  refine ⟨6 * 7 ^ h, by positivity, fun k x => a (e k).1 x (e k).2,
    fun k y => b (e k).1 y (e k).2, fun z k => c (e k).1 z (e k).2, ?_⟩
  intro x y z
  refine (e.sum_comp (fun p => c p.1 z p.2 * (a p.1 x p.2 * b p.1 y p.2))).trans ?_
  rw [Fintype.sum_prod_type, ← sevenOrthogonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [I, a, b, c, Fintype.sum_sum_type, Fintype.sum_prod_type, mul_ite]

end Boost.Paint
