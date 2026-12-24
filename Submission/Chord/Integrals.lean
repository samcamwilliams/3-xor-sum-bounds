/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Base
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace Matrix

namespace Boost.Chord

abbrev V4 := Fin 4 → ℝ
abbrev Pos4 : Set V4 := Set.Ici 0

def moment (M : Matrix (Fin 4) (Fin 4) ℝ) :=
  (∑ i, ∑ j, M i j * (if i = j then 2 else 1)) / 20

def exponent (M : Matrix (Fin 4) (Fin 4) ℝ) (x : V4) :=
  Real.exp (-(∑ i, ∑ j, M i j * x i * x j))

def LowerIntegral : Prop := ∀ (M : Matrix (Fin 4) (Fin 4) ℝ),
    IntegrableOn (exponent M) Pos4 → 0 < moment M →
    1 / (12 * (moment M)^2) ≤ ∫ x in Pos4, exponent M x

def gram (a b c : E) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ⟪![a,b,c] i, ![a,b,c] j⟫

def cols (h : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun i j =>
  if j = (3 : Fin 4) then 1/(∑ l, h l) else if j = i.castSucc then 1/h i else 0

def LiftIntegral : Prop := ∀ (a b c : E) (h : Fin 3 → ℝ),
    (∀ i, 0 < h i) → 0 < (gram a b c).det →
    let M := (cols h)ᵀ * (gram a b c)⁻¹ * cols h
    IntegrableOn (exponent M) Pos4 ∧
    ∫ x in Pos4, exponent M x =
      Real.sqrt (gram a b c).det * (∏ i, h i) * (∑ i, h i) * ∫ x, kernel x * gap a b c x

end Boost.Chord
