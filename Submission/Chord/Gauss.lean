/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Base
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
open MeasureTheory Real Submodule
open scoped RealInnerProductSpace

namespace Boost.Chord

private theorem abs_gaussian : (∫ t : ℝ, exp (-(t^2)) * |t|) = 1 := by
  have half : (∫ t : ℝ in Set.Ioi 0, t * exp (-(t^2))) = (2:ℝ)⁻¹ := by
    rw [← Complex.ofReal_inj, ← integral_complex_ofReal]
    simpa [Complex.ofReal_exp] using integral_mul_cexp_neg_mul_sq (b := 1) (by simp)
  have h := integral_comp_abs (f := fun t => t * exp (-(t^2)))
  rw [half] at h
  simpa [mul_comm] using h

private theorem kernel_coord (g : ℝ → ℝ) :
    (∫ x : E, kernel x * g (x 0)) = (∫ t : ℝ, exp (-(t^2)) * g t) * π := by
  let f : Fin 3 → ℝ → ℝ := ![fun t => exp (-(t^2)) * g t,
    fun t => exp (-(t^2)), fun t => exp (-(t^2))]
  have plain : (∫ t : ℝ, exp (-(t^2))) = √π := by simpa using integral_gaussian 1
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  calc
    _ = ∫ x : Fin 3 → ℝ, ∏ i, f i (x i) := by
      congr 1
      funext x
      simp [kernel, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
        Fin.prod_univ_three, f, Real.exp_add]
      ring
    _ = _ := by
      rw [integral_fintype_prod_volume_eq_prod (E := fun _ => ℝ) f, Fin.prod_univ_three]
      simp [f, plain, mul_assoc, Real.mul_self_sqrt pi_pos.le]

private theorem kernel_abs (a : E) : (∫ x, kernel x * |⟪a,x⟫|) = ‖a‖ * π := by
  let v : E := EuclideanSpace.single 0 ‖a‖
  let R := (ℝ ∙ (v - a))ᗮ.reflection
  have hR : R v = a := reflection_sub (by simp [v])
  rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding]
  calc
    _ = ∫ x : E, ‖a‖ * (kernel x * |x 0|) := by
      congr 1
      funext x
      have hi : ⟪a,R x⟫ = ‖a‖ * x 0 := by
        rw [← hR, R.inner_map_map, hR]
        simp [v, EuclideanSpace.inner_single_left]
      rw [hi, abs_mul, abs_norm]
      simp only [kernel, R.norm_map]
      ring
    _ = _ := by rw [integral_const_mul, kernel_coord abs, abs_gaussian, one_mul]

private def gaussMeasure : Measure E :=
  volume.withDensity (fun x => ENNReal.ofReal ((2/π) * kernel x))

private theorem gauss_integral (f : E → ℝ) :
    (∫ x, f x ∂gaussMeasure) = (2/π) * ∫ x, kernel x * f x := by
  have hp (x : E) : 0 ≤ (2/π) * kernel x := by unfold kernel; positivity
  unfold gaussMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold kernel; fun_prop)
    (by simp)]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul, mul_assoc, integral_const_mul]

private theorem gauss_segment (a : E) :
    (∫ x, |⟪a,x⟫| ∂gaussMeasure) = 2 * ‖a‖ := by
  rw [gauss_integral, kernel_abs]
  field_simp

private theorem gauss_finite : IsFiniteMeasure gaussMeasure := by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
  apply Integrable.of_integral_ne_zero
  rw [gauss_integral, kernel_coord (fun _ => 1)]
  have plain : (∫ t : ℝ, exp (-(t^2))) = √π := by simpa using integral_gaussian 1
  simp only [mul_one, plain]
  positivity

private theorem gauss_abs_int (a : E) : Integrable (fun x => |⟪a,x⟫|) gaussMeasure := by
  by_cases ha : a = 0
  · simp [ha]
  apply Integrable.of_integral_ne_zero
  rw [gauss_segment]
  exact mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr ha)

private theorem gauss_moment : Integrable (fun x => ‖x‖) gaussMeasure := by
  have hi (i : Fin 3) : Integrable (fun x : E => |x i|) gaussMeasure := by
    simpa [EuclideanSpace.inner_single_left] using gauss_abs_int (EuclideanSpace.single i 1)
  refine ((hi 0 |>.add (hi 1)).add (hi 2)).mono' continuous_norm.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, norm_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  nlinarith [mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
    mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2)),
    mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2))]

private theorem gauss_tri_int (a b : E) : Integrable (tri a b) gaussMeasure := by
  have hi (v : E) : Integrable (fun x => ⟪v,x⟫) gaussMeasure := by
    apply (integrable_norm_iff (by fun_prop)).mp
    simpa only [Real.norm_eq_abs] using gauss_abs_int v
  exact (integrable_zero E ℝ gaussMeasure).sup ((hi a).sup (hi b))

private theorem tri_pair (a b x : E) :
    tri a b x + tri a b (-x) = (|⟪a,x⟫| + |⟪b,x⟫| + |⟪a-b,x⟫|) / 2 := by
  simp only [tri, inner_neg_right, inner_sub_left, abs_eq_max_neg, max_def]
  grind

private theorem gauss_tri (a b : E) :
    (∫ x, tri a b x ∂gaussMeasure) = (‖a‖+‖b‖+‖a-b‖)/2 := by
  have hneg : (∫ x, tri a b (-x) ∂gaussMeasure) = ∫ x, tri a b x ∂gaussMeasure := by
    rw [gauss_integral, gauss_integral,
      ← integral_neg_eq_self (fun x => kernel x * tri a b x) volume]
    simp only [kernel, norm_neg]
  have hi : Integrable (fun x => tri a b (-x)) gaussMeasure := by
    have he : (fun x => tri a b (-x)) = tri (-a) (-b) := by
      funext x
      simp [tri]
    rw [he]
    exact gauss_tri_int (-a) (-b)
  have hs : (∫ x, tri a b x ∂gaussMeasure) + (∫ x, tri a b (-x) ∂gaussMeasure) =
      (2 * ‖a‖ + 2 * ‖b‖ + 2 * ‖a-b‖) / 2 := by
    rw [← integral_add (gauss_tri_int a b) hi]
    simp_rw [tri_pair]
    have hab : Integrable (fun x => |⟪a,x⟫| + |⟪b,x⟫|) gaussMeasure :=
      (gauss_abs_int a).add (gauss_abs_int b)
    rw [integral_div, integral_add hab
      (gauss_abs_int (a-b)), integral_add (gauss_abs_int a) (gauss_abs_int b),
      gauss_segment, gauss_segment, gauss_segment]
  rw [hneg] at hs
  linarith

theorem gaussian : ∃ μ, Calibrated μ ∧ GaussianLaw μ :=
  ⟨gaussMeasure, ⟨gauss_finite, gauss_moment, gauss_tri⟩, fun f _ _ => gauss_integral f⟩

end Boost.Chord
