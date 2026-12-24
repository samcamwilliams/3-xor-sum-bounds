/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Base
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology ENNReal

namespace Boost.Chord
namespace UniqueProof

variable {μ ν : Measure E}

def weight (a x : E) : ℝ := max 0 ⟪a, x⟫

def normalize (a x : E) : E := ⟪a, x⟫⁻¹ • x

def projected (μ : Measure E) (a : E) : Measure E :=
  (μ.withDensity fun x => ENNReal.ofReal (weight a x)).map (normalize a)

lemma inner_int (hm : Calibrated μ) (a : E) : Integrable (fun x => ⟪a, x⟫) μ := by
  refine (hm.moment.const_mul ‖a‖).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (continuous_const.inner continuous_id).aestronglyMeasurable
  · exact norm_inner_le_norm a x

lemma weight_int (hm : Calibrated μ) (a : E) : Integrable (weight a) μ := by
  exact (integrable_zero E ℝ μ).sup (inner_int hm a)

lemma tri_int (hm : Calibrated μ) (a b : E) : Integrable (tri a b) μ := by
  exact (integrable_zero E ℝ μ).sup ((inner_int hm a).sup (inner_int hm b))

lemma projected_finite (hm : Calibrated μ) (a : E) : IsFiniteMeasure (projected μ a) := by
  have : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (weight a x)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
      show 0 ≤ weight a x from le_max_left _ _)).mp (weight_int hm a).hasFiniteIntegral
  unfold projected
  infer_instance

lemma integral_projected (μ : Measure E) (a : E) {f : E → ℝ} (hf : Measurable f) :
    ∫ y, f y ∂projected μ a = ∫ x, weight a x * f (normalize a x) ∂μ := by
  have hw : Measurable (fun x => ENNReal.ofReal (weight a x)) := by
    unfold weight
    fun_prop
  have hp : Measurable (normalize a) := by unfold normalize; fun_prop
  unfold projected
  rw [integral_map hp.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw (Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top)]
  congr with x
  rw [ENNReal.toReal_ofReal (show 0 ≤ weight a x from le_max_left _ _), smul_eq_mul]

lemma difference (d a x : E) (r : ℝ) :
    tri (r • d) a x - tri (r • d) 0 x =
      max (max 0 (r * ⟪d, x⟫)) ⟪a, x⟫ - max 0 (r * ⟪d, x⟫) := by
  simp only [tri, real_inner_smul_left, inner_zero_left, ← max_assoc,
    max_eq_left (le_max_left (0 : ℝ) (r * ⟪d, x⟫))]

lemma difference_bound (d a x : E) (r : ℝ) :
    ‖tri (r • d) a x - tri (r • d) 0 x‖ ≤ weight a x := by
  rw [difference, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
  refine sub_le_iff_le_add.mpr (max_le (le_add_of_nonneg_left (le_max_left _ _)) ?_)
  exact le_add_of_le_of_nonneg (le_max_right _ _) (le_max_left _ _)

lemma difference_limit (d a x : E) :
    Tendsto (fun r : ℝ => tri (r • d) a x - tri (r • d) 0 x) atTop
      (𝓝 (if ⟪d, x⟫ ≤ 0 then weight a x else 0)) := by
  apply tendsto_const_nhds.congr'
  by_cases hd : ⟪d, x⟫ ≤ 0
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rw [difference, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hr hd), sub_zero, if_pos hd]
    rfl
  · filter_upwards [eventually_ge_atTop (⟪a, x⟫ / ⟪d, x⟫)] with r hr
    have hax := (div_le_iff₀ (lt_of_not_ge hd)).mp hr
    rw [difference, max_eq_left (hax.trans (le_max_right _ _)), sub_self, if_neg hd]

lemma integral_limit (hm : Calibrated μ) (d a : E) :
    Tendsto (fun r : ℝ => (‖r • d‖ + ‖a‖ + ‖r • d - a‖) / 2 -
      (‖r • d‖ + ‖(0 : E)‖ + ‖r • d - (0 : E)‖) / 2) atTop
      (𝓝 (∫ x, if ⟪d, x⟫ ≤ 0 then weight a x else 0 ∂μ)) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun (r : ℝ) x => tri (r • d) a x - tri (r • d) 0 x)
    (f := fun x => if ⟪d, x⟫ ≤ 0 then weight a x else 0) (weight a)
    (Eventually.of_forall fun r => ((tri_int hm (r • d) a).sub
      (tri_int hm (r • d) 0)).aestronglyMeasurable)
    (Eventually.of_forall fun r => Eventually.of_forall fun x => difference_bound d a x r)
    (weight_int hm a) (Eventually.of_forall fun x => difference_limit d a x)
  simpa only [integral_sub (tri_int hm _ _) (tri_int hm _ _), hm.test] using h

lemma halfspace (μ : Measure E) (a b : E) (t : ℝ) :
    (projected μ a).real {y | ⟪b, y⟫ ≤ t} =
      ∫ x, if ⟪b - t • a, x⟫ ≤ 0 then weight a x else 0 ∂μ := by
  have hs : MeasurableSet {y | ⟪b, y⟫ ≤ t} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [← integral_indicator_one hs, integral_projected μ a (measurable_one.indicator hs)]
  congr with x
  by_cases hx : 0 < ⟪a, x⟫
  · have he : (normalize a x ∈ {y | ⟪b, y⟫ ≤ t}) ↔ ⟪b - t • a, x⟫ ≤ 0 := by
      rw [mem_ofPred_eq, normalize, real_inner_smul_right, inv_mul_eq_div, div_le_iff₀ hx,
        inner_sub_left, real_inner_smul_left, sub_nonpos]
    simp only [indicator, he, Pi.one_apply, mul_ite, mul_one, mul_zero]
  · simp [weight, max_eq_left (le_of_not_gt hx)]

lemma projected_eq (hm : Calibrated μ) (hn : Calibrated ν) (a : E) :
    projected μ a = projected ν a := by
  have := projected_finite hm a
  have := projected_finite hn a
  apply Measure.ext_of_charFun
  funext b
  rw [charFun_eq_charFunDual_toDualMap, charFun_eq_charFunDual_toDualMap,
    charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  suffices (projected μ a).map (InnerProductSpace.toDualMap ℝ E b) =
      (projected ν a).map (InnerProductSpace.toDualMap ℝ E b) by rw [this]
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  change projected μ a {y | ⟪b, y⟫ ≤ t} = projected ν a {y | ⟪b, y⟫ ≤ t}
  rw [← ofReal_measureReal (measure_ne_top (projected μ a) _),
    ← ofReal_measureReal (measure_ne_top (projected ν a) _), halfspace, halfspace]
  exact congrArg ENNReal.ofReal (tendsto_nhds_unique (integral_limit hm _ a)
    (integral_limit hn _ a))

lemma four_difference (a b c x : E) :
    four a b c x - tri b c x = weight a x * max 0 (1 - tri b c (normalize a x)) := by
  have hf : four a b c x = max (tri b c x) ⟪a, x⟫ := by
    unfold four tri
    simp only [max_left_comm, max_comm]
  have ht : 0 ≤ tri b c x := le_max_left _ _
  rw [hf, ← max_sub_sub_right, sub_self]
  by_cases hx : 0 < ⟪a, x⟫
  · have he : ⟪a, x⟫ * tri b c (normalize a x) = tri b c x := by
      simp only [tri, normalize, real_inner_smul_right, mul_max_of_nonneg _ _ hx.le,
        mul_zero, mul_inv_cancel_left₀ hx.ne']
    rw [weight, max_eq_right hx.le, mul_max_of_nonneg _ _ hx.le, mul_zero,
      mul_sub, mul_one, he]
  · rw [weight, max_eq_left (le_of_not_gt hx), zero_mul,
      max_eq_left (sub_nonpos.mpr ((le_of_not_gt hx).trans ht))]

lemma four_formula (hm : Calibrated μ) (a b c : E) :
    (∫ x, four a b c x ∂μ) - (‖b‖ + ‖c‖ + ‖b - c‖) / 2 =
      ∫ y, max 0 (1 - tri b c y) ∂projected μ a := by
  have hf : Integrable (four a b c) μ := (tri_int hm a b).sup (inner_int hm c)
  rw [← hm.test, ← integral_sub hf (tri_int hm b c), integral_projected μ a (by
    unfold tri
    fun_prop)]
  exact integral_congr_ae (Eventually.of_forall (four_difference a b c))

end UniqueProof

open UniqueProof in
theorem unique {μ ν : Measure E} (hm : Calibrated μ) (hn : Calibrated ν) (a b c : E) :
    (∫ x, four a b c x ∂μ) = (∫ x, four a b c x ∂ν) := by
  have h := four_formula hm a b c
  rw [projected_eq hm hn, ← four_formula hn] at h
  exact sub_left_injective h

end Boost.Chord
