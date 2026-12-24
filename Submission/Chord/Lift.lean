/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.LiftMatrix
import Submission.Chord.LiftSlice
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
open MeasureTheory Matrix
open scoped RealInnerProductSpace Matrix

namespace Boost.Chord
namespace Lift

theorem coord_preserving : MeasurePreserving (fun z : ℝ × E => coord z.1 z.2)
    (volume.prod volume) volume := by
  have hp := ((volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm _).comp
    ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_ofLp (Fin 3)))
  convert! hp using 1
  funext z j
  simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv_apply, Prod.map_fst, Prod.map_snd, id_eq, Fin.insertNth_zero', coord]

theorem transport (A : Matrix (Fin 4) (Fin 4) ℝ) (ha : 0 < |A.det|)
    (f : V4 → ℝ) (hf : Measurable f) (r : ℝ)
    (hs : ∀ F : ℝ × E → ℝ, Measurable F →
      (∀ u x, F (u,x) = f (A *ᵥ coord u x)) →
      Integrable F (volume.prod volume) ∧ (∫ z, F z ∂volume.prod volume) = r) :
    Integrable f ∧ (∫ t, f t) = |A.det| * r := by
  let T := (⇑A.toLin') ∘ (fun z : ℝ × E => coord z.1 z.2)
  have hA := A.toLin'.continuous_of_finiteDimensional.measurable
  have hT : Measurable T := hA.comp coord_preserving.measurable
  have hm : Measure.map T (volume.prod volume) = ENNReal.ofReal |A.det|⁻¹ • volume := by
    unfold T
    rw [← Measure.map_map hA coord_preserving.measurable,
      coord_preserving.map_eq, Real.map_matrix_volume_pi_eq_smul_volume_pi (abs_pos.mp ha), abs_inv]
  obtain ⟨hi, he⟩ := hs (f ∘ T) (hf.comp hT) (fun _ _ => rfl)
  rw [← integrable_map_measure hf.aestronglyMeasurable hT.aemeasurable, hm,
    integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr ha))
      ENNReal.ofReal_ne_top] at hi
  refine ⟨hi, ?_⟩
  have hi' := integral_map (μ := volume.prod volume) hT.aemeasurable (f := f)
    hf.aestronglyMeasurable
  rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr ha).le,
    smul_eq_mul] at hi'
  rw [← he]
  exact (mul_inv_cancel_left₀ ha.ne' _).symm.trans (congrArg (|A.det| * ·) hi')

theorem jac_mem (a b c : E) (h : Fin 3 → ℝ) (hh : ∀ i, 0 < h i) (u : ℝ) (x : E) :
    jac a b c h *ᵥ coord u x ∈ Pos4 ↔ u ∈ slice a b c x := by
  have hs := Finset.sum_pos (s := Finset.univ) (fun i _ => hh i) Finset.univ_nonempty
  change (∀ i, 0 ≤ (jac a b c h *ᵥ coord u x) i) ↔ _
  rw [Fin.forall_fin_succ', jac_last, mul_nonneg_iff_of_pos_left hs, and_comm]
  simp only [jac_apply, mul_nonneg_iff_of_pos_left (hh _), sub_nonneg, slice, Set.mem_Icc,
    le_min_iff]
  simp [Fin.forall_fin_succ]

end Lift
open Lift

theorem lift_integral : LiftIntegral := by
  classical
  intro a b c h hh hg M
  have hpos : MeasurableSet Pos4 := measurableSet_Ici
  have hm : Continuous (exponent M) := by
    unfold exponent
    fun_prop
  have ha : 0 < |(jac a b c h).det| := by
    rw [jac_abs a b c h hh]
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr hg) (Finset.prod_pos (fun i _ => hh i)))
      (Finset.sum_pos (fun i _ => hh i) Finset.univ_nonempty)
  rw [← integrable_indicator_iff hpos, ← integral_indicator hpos, ← jac_abs a b c h hh]
  apply transport _ ha _ (hm.measurable.indicator hpos)
  intro F hF he
  refine slices a b c F hF fun u x => ?_
  simp only [he, Set.indicator_apply, jac_mem _ _ _ _ hh, M, exponent_jac _ _ _ _ hh hg]

end Boost.Chord
