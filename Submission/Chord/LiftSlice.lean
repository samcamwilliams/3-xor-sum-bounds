/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Integrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace

namespace Boost.Chord.Lift

theorem radial : Integrable (fun x : E => ‖x‖ * kernel x) := by
  apply (integrable_fun_norm_addHaar (volume : Measure E)
    (f := fun r => r * Real.exp (-(r ^ 2)))).2
  have hint := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) (by norm_num)
    (s := ((3 : ℕ) : ℝ)) (by norm_num)
  simp only [Real.rpow_natCast, neg_mul, one_mul] at hint
  convert hint using 1
  funext r
  simp [E, ← mul_assoc, pow_succ]

theorem gap_integrable (a b c : E) : Integrable (fun x => kernel x * gap a b c x) := by
  have hcont : Continuous (fun x => kernel x * gap a b c x) := by
    unfold kernel gap
    fun_prop
  apply (radial.const_mul ‖a‖).mono' hcont.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun x => ?_
  have hk : 0 ≤ kernel x := (Real.exp_pos _).le
  have hgap : 0 ≤ gap a b c x := le_max_left _ _
  have hm : gap a b c x ≤ ‖a‖ * ‖x‖ :=
    max_le (by positivity) ((min_le_left _ _).trans (real_inner_le_norm a x))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk hgap), ← mul_assoc, mul_comm _ (kernel x)]
  exact mul_le_mul_of_nonneg_left hm hk

def slice (a b c x : E) : Set ℝ := Set.Icc 0 (min ⟪a,x⟫ (min ⟪b,x⟫ ⟪c,x⟫))

theorem slices (a b c : E) (F : ℝ × E → ℝ) (hF : Measurable F)
    (hs : ∀ u x, F (u,x) = (slice a b c x).indicator (fun _ => kernel x) u) :
    Integrable F (volume.prod volume) ∧
    (∫ z, F z ∂volume.prod volume) = ∫ x, kernel x * gap a b c x := by
  have hs' (x : E) : (fun u => F (u,x)) = (slice a b c x).indicator (fun _ => kernel x) :=
    funext fun u => hs u x
  have hnorm (u : ℝ) (x : E) : ‖F (u,x)‖ = F (u,x) := by
    rw [hs, Real.norm_eq_abs, abs_of_nonneg]
    exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  have he (x : E) : (∫ u, F (u,x)) = kernel x * gap a b c x := by
    rw [hs' x, integral_indicator (show MeasurableSet (slice a b c x) from measurableSet_Icc),
      setIntegral_const, slice, Real.volume_real_Icc, sub_zero, smul_eq_mul, gap, max_comm, mul_comm]
  have hi : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff' hF.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [hs', slice, integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const isCompact_Icc.measure_lt_top.ne
    · simp_rw [hnorm, he]
      exact gap_integrable a b c
  exact ⟨hi, (integral_prod_symm F hi).trans (by simp_rw [he])⟩

end Boost.Chord.Lift
