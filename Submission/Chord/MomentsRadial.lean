/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.MomentsConvolution

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Boost.Chord.Moments

abbrev orth (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => volume.restrict (Ici (0 : ℝ)))

lemma orth_eq (n : ℕ) : volume.restrict (Ici (0 : Fin n → ℝ)) = orth n := by
  rw [volume_pi, ← pi_univ_Ici, Measure.restrict_pi_pi]
  rfl

lemma split {n : ℕ} (p : Fin (n+1) → ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, (∏ i, ew (p i) (x i)) * f (∑ i, x i) ∂orth (n+1)) =
    ∫⁻ t in Ici (0 : ℝ), ew (p 0) t *
      ∫⁻ y, (∏ i : Fin n, ew (p i.succ) (y i)) * f (t + ∑ i, y i) ∂orth n := by
  have hp := (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) => ℝ)
    (fun _ => volume.restrict (Ici (0 : ℝ))) 0).symm
  unfold orth
  rw [← hp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk,
    Fin.cons_succ, cast_eq, Fin.cons_zero]
  rw [lintegral_prod _ (Measurable.aemeasurable (by fun_prop))]
  apply lintegral_congr
  intro t
  simp only [mul_assoc, lintegral_const_mul' _ _ (show ew (p 0) t ≠ ∞ from ENNReal.ofReal_ne_top)]

lemma radial {n : ℕ} (p : Fin (n+1) → ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, (∏ i, ew (p i) (x i)) * f (∑ i, x i) ∂orth (n+1)) =
      ∫⁻ s in Ici (0 : ℝ), ew ((∑ i, p i)+n) s * f s := by
  induction n generalizing f with
  | zero =>
    rw [split p hf]
    simp [lintegral_const, orth, Measure.pi_empty_univ]
  | succ n ih =>
    rw [split p hf, Fin.sum_univ_succ, show p 0 + (∑ i : Fin (n+1), p i.succ) + (n+1) =
      p 0 + ((∑ i : Fin (n+1), p i.succ) + n) + 1 by omega, ← ew_collapse _ _ hf]
    apply lintegral_congr
    intro t
    rw [lintegral_const_mul _ (by fun_prop), ih (fun i => p i.succ)
      (f := fun r => f (t+r)) (by fun_prop)]

lemma radial_real {n : ℕ} (p : Fin (n+1) → ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) :
    (∫ x in Ici (0 : Fin (n+1) → ℝ), (∏ i, weight (p i) (x i)) * f (∑ i, x i)) =
      ∫ s in Ici (0 : ℝ), weight ((∑ i, p i)+n) s * f s := by
  have hL : 0 ≤ᵐ[volume.restrict (Ici (0 : Fin (n+1) → ℝ))]
      (fun x => (∏ i, weight (p i) (x i)) * f (∑ i, x i)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    exact mul_nonneg (Finset.prod_nonneg fun i _ => weight_nonneg _ (hx i)) (hn _)
  have hR : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] (fun s => weight ((∑ i, p i)+n) s * f s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact mul_nonneg (weight_nonneg _ hs) (hn _)
  rw [integral_eq_lintegral_of_nonneg_ae hL (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_eq_lintegral_of_nonneg_ae hR (Continuous.aestronglyMeasurable (by fun_prop))]
  congr 1
  have he := radial p hf.measurable.ennreal_ofReal
  rw [← orth_eq] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply setLIntegral_congr_fun measurableSet_Ici
    intro x hx
    have hw : ∀ i ∈ Finset.univ, 0 ≤ weight (p i) (x i) := fun i _ => weight_nonneg _ (hx i)
    dsimp only [ew]
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg hw), ENNReal.ofReal_prod_of_nonneg hw]
  · apply setLIntegral_congr_fun measurableSet_Ici
    intro s hs
    exact (ENNReal.ofReal_mul (weight_nonneg _ hs)).symm

end Boost.Chord.Moments
