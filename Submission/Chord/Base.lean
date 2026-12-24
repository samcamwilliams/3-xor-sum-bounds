/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace

namespace Boost.Chord

abbrev E := EuclideanSpace ℝ (Fin 3)

def tri (a b x : E) := max 0 (max ⟪a,x⟫ ⟪b,x⟫)

def four (a b c x : E) := max (tri a b x) ⟪c,x⟫

def gap (a b c x : E) := max 0 (min ⟪a,x⟫ (min ⟪b,x⟫ ⟪c,x⟫))

structure Calibrated (μ : Measure E) : Prop where
  finite : IsFiniteMeasure μ
  moment : Integrable (fun x => ‖x‖) μ
  test : ∀ a b, ∫ x, tri a b x ∂μ = (‖a‖+‖b‖+‖a-b‖)/2

def kernel (x : E) := Real.exp (-(‖x‖^2))

def GaussianLaw (μ : Measure E) := ∀ f : E → ℝ, Continuous f →
  (∀ x, 0 ≤ f x) → (∫ x, f x ∂μ) = (2/Real.pi) * ∫ x, kernel x * f x

def FramePrice : Prop := ∀ (a b c : E) (h : ℝ),
  (∃ μ, Calibrated μ ∧ (∫ x, four a b c x ∂μ) ≤ h) →
  (dist a b + dist b c + dist c a)/2 + (2/Real.pi) * (∫ x, kernel x * gap a b c x) ≤ h

end Boost.Chord
