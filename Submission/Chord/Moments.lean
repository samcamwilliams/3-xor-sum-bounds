/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.MomentsGaussian

noncomputable section
open MeasureTheory

namespace Boost.Chord
namespace Moments

def correction (M : Matrix (Fin 4) (Fin 4) ℝ) (k : ℝ) (x : V4) :=
  ∑ i, ∑ j, (k - M i j) * quad k i j x

lemma tangent (M : Matrix (Fin 4) (Fin 4) ℝ) (k : ℝ) (x : V4) :
    base k x + correction M k x ≤ exponent M x := by
  let r := -k * (∑ i, x i)^2
  let t := -(∑ i, ∑ j, M i j * x i * x j)
  have hc : correction M k x = (t-r) * base k x := by
    unfold correction quad t r
    rw [neg_mul, neg_sub_neg]
    simp only [sq, sub_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib, mul_assoc]
    exact congrArg (fun v => v - ∑ i, ∑ j, M i j * (x i * (x j * base k x)))
      (Finset.sum_comm (f := fun i j => k * (x i * (x j * base k x))))
  rw [hc, ← one_add_mul]
  change (1 + (t-r)) * Real.exp r ≤ Real.exp t
  calc
    _ ≤ Real.exp (t-r) * Real.exp r := by
      rw [add_comm]
      exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, sub_add_cancel]

lemma correction_int (M : Matrix (Fin 4) (Fin 4) ℝ) {k : ℝ} (hk : 0 < k) :
    IntegrableOn (correction M k) Pos4 := by
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (quad_int hk i j).const_mul _

lemma correction_zero (M : Matrix (Fin 4) (Fin 4) ℝ) (hk : 0 < moment M) :
    (∫ x in Pos4, correction M (moment M) x) = 0 := by
  have hi (i j : Fin 4) : Integrable (fun x => (moment M - M i j) * quad (moment M) i j x)
      (volume.restrict Pos4) := (quad_int hk i j).const_mul _
  have hc : ∑ i, ∑ j, coeff i j = 20 := by
    have h (i j : Fin 4) : coeff i j = (if i = j then 1 else 0) + 1 := by
      unfold coeff; split <;> norm_num
    norm_num [h, Finset.sum_add_distrib]
  unfold correction
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul,
    quad_integral hk, ← mul_div_assoc, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hc]
  unfold moment coeff
  ring

end Moments

open Moments in
theorem moments : LowerIntegral := by
  intro M hm hk
  have hi := base_int hk
  have hj := correction_int M hk
  calc
    _ = ∫ x in Pos4, base (moment M) x + correction M (moment M) x := by
      rw [integral_add hi hj, base_integral hk, correction_zero M hk, add_zero]
    _ ≤ _ := integral_mono (hi.add hj) hm (tangent M (moment M))

end Boost.Chord
