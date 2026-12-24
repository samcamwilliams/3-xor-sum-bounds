/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Integrals
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Boost.Chord.Moments

def weight (n : ℕ) (x : ℝ) := x ^ n / (n.factorial : ℝ)

@[fun_prop] lemma weight_cont (n : ℕ) : Continuous (weight n) := by
  unfold weight
  fun_prop

lemma weight_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ weight n x := by
  unfold weight
  positivity

lemma weight_deriv (n : ℕ) (x : ℝ) : HasDerivAt (weight (n+1)) (weight n x) x := by
  unfold weight
  convert! ((hasDerivAt_id' x).fun_pow (n+1)).div_const ((n+1).factorial : ℝ) using 1
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, mul_one]
  rw [mul_div_mul_left _ _ (by positivity)]

@[simp] lemma weight_zero (n : ℕ) : weight (n+1) 0 = 0 := by simp [weight]

lemma weight_convolution (a b : ℕ) (s : ℝ) :
    (∫ x in (0 : ℝ)..s, weight a x * weight b (s-x)) = weight (a+b+1) s := by
  induction b generalizing a with
  | zero =>
    simp only [show weight 0 = fun _ => 1 by ext; simp [weight], mul_one, Nat.add_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => weight_deriv a x)
      ((weight_cont a).intervalIntegrable _ _), weight_zero, sub_zero]
  | succ b ih =>
    have hd : ∀ x : ℝ, HasDerivAt (fun t => weight (b+1) (s-t)) (-weight b (s-x)) x := by
      intro x
      simpa [Function.comp_def] using (weight_deriv b (s-x)).comp x
        ((hasDerivAt_id' x).const_sub s)
    have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := s)
      (u' := fun t => -weight b (s-t)) (v' := weight a)
      (fun x _ => hd x) (fun x _ => weight_deriv a x)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ((weight_cont a).intervalIntegrable _ _)
    simp only [sub_self, weight_zero, zero_mul, mul_zero, sub_zero, neg_mul,
      intervalIntegral.integral_neg, sub_neg_eq_add, zero_add] at hh
    simp_rw [mul_comm (weight a _) (weight (b+1) _), hh,
      mul_comm (weight b _) (weight (a+1) _), ih, show a+1+b = a+(b+1) by omega]

def ew (n : ℕ) (x : ℝ) := ENNReal.ofReal (weight n x)

@[fun_prop] lemma ew_meas (n : ℕ) : Measurable (ew n) :=
  (weight_cont n).measurable.ennreal_ofReal

lemma ew_convolution (a b : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (∫⁻ x in Icc (0 : ℝ) s, ew a x * ew b (s-x)) = ew (a+b+1) s := by
  unfold ew
  rw [← weight_convolution, intervalIntegral.integral_of_le hs, restrict_Ioc_eq_restrict_Icc,
    ofReal_integral_eq_lintegral_ofReal]
  · apply setLIntegral_congr_fun measurableSet_Icc
    intro x hx
    exact (ENNReal.ofReal_mul (weight_nonneg a hx.1)).symm
  · exact Continuous.integrableOn_Icc (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg (weight_nonneg a hx.1) (weight_nonneg b (sub_nonneg.mpr hx.2))

lemma ew_collapse (a b : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in Ici (0 : ℝ), ∫⁻ y in Ici (0 : ℝ), ew a x * (ew b y * f (x+y))) =
      ∫⁻ s in Ici (0 : ℝ), ew (a+b+1) s * f s := by
  let g := fun (x s : ℝ) => if x ≤ s then ew a x * ew b (s-x) * f s else 0
  have hg : Measurable (Function.uncurry g) := by
    unfold Function.uncurry g
    exact Measurable.ite (measurableSet_le measurable_fst measurable_snd) (by fun_prop)
      measurable_const
  calc
    _ = ∫⁻ x in Ici (0 : ℝ), ∫⁻ s in Ici (0 : ℝ), g x s := by
      apply setLIntegral_congr_fun measurableSet_Ici
      intro x hx
      dsimp only
      have hsub : Ici x ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr hx
      have heq : g x = (Ici x).indicator (fun s => ew a x * ew b (s-x) * f s) := by
        ext s
        simp [g, Set.indicator]
      rw [heq, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        inter_eq_self_of_subset_left hsub, ← (measurePreserving_add_left volume x).setLIntegral_comp_preimage
          (s := Ici x) measurableSet_Ici (by fun_prop)]
      simp [show (fun t : ℝ => x+t) ⁻¹' Ici x = Ici 0 by ext; simp, mul_assoc]
    _ = ∫⁻ s in Ici (0 : ℝ), ∫⁻ x in Ici (0 : ℝ), g x s :=
      lintegral_lintegral_swap hg.aemeasurable
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Ici
      intro s hs
      dsimp only
      have heq : (fun x => g x s) = (Iic s).indicator (fun x => ew a x * ew b (s-x) * f s) := by
        ext x
        simp [g, Set.indicator]
      rw [heq, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        inter_comm, Ici_inter_Iic, lintegral_mul_const _ (by fun_prop), ew_convolution a b hs]

end Boost.Chord.Moments
