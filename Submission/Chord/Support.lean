/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.SupportTests
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

noncomputable section
open MeasureTheory CompactlySupported
open scoped Classical RealInnerProductSpace
namespace Boost.Chord
open OAI.LinearAlgebra.SpectralBooks

namespace Pricing

theorem represent (L : Test →ₗ[ℝ] ℝ) (hl : Monotone L) :
    ∃ μ : Measure E, IsFiniteMeasure μ ∧ Integrable (fun x => ‖x‖) μ ∧
      ∀ g : E → ℝ, ∀ hg : Continuous g,
        (∫ x, g x ∂μ) = L ⟨fun x => g x,hg.comp continuous_subtype_val⟩ := by
  let forget : C_c(Sphere, ℝ) →ₗ[ℝ] Test :=
    { toFun := fun h => h.toContinuousMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Λ : C_c(Sphere, ℝ) →ₚ[ℝ] ℝ := ⟨L.comp forget,fun _ _ h => hl h⟩
  let ν := RealRMK.rieszMeasure Λ
  let incl : Sphere → E := Subtype.val
  have hi : Continuous incl := continuous_subtype_val
  refine ⟨ν.map incl,Measure.isFiniteMeasure_map ν incl,?_,?_⟩
  · apply (integrable_map_measure continuous_norm.aestronglyMeasurable hi.aemeasurable).mpr
    exact hi.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  intro g hg
  rw [integral_map hi.aemeasurable hg.aestronglyMeasurable]
  let h : Test := ⟨g ∘ incl,hg.comp hi⟩
  exact RealRMK.integral_rieszMeasure Λ (CompactlySupportedContinuousMap.continuousMapEquiv h)

end Pricing

open Pricing

theorem support {X : Type} [MetricSpace X] (P : SpectralPlacementPrices ℚ X)
    (f : E → X) (n : E)
    (hf : ∀ u v, 0 ≤ ⟪n,u⟫ → 0 ≤ ⟪n,v⟫ → dist (f u) (f v) = dist u v)
    (a b c : E) (ha : 0 ≤ ⟪n,a⟫) (hb : 0 ≤ ⟪n,b⟫) (hc : 0 ≤ ⟪n,c⟫) :
    ∃ μ, Calibrated μ ∧ (∫ x, four a b c x ∂μ) ≤ P.diagonal {f 0,f a,f b,f c} := by
  let D : Chart X := ⟨f,n,hf⟩
  obtain ⟨L,hl,H,G⟩ := functional P D
  obtain ⟨μ,fin,mom,eq⟩ := represent L hl
  refine ⟨μ,⟨fin,mom,fun u v => ?_⟩,?_⟩
  · rw [eq (tri u v) (by unfold tri; fun_prop)]
    exact tests P D L H G u v
  rw [eq (four a b c) (by unfold four tri; fun_prop)]
  exact H _ _ (upper_quad P D a b c ha hb hc)

end Boost.Chord
