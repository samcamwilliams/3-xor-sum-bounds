/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Integrals
import Submission.Curve.Geometry

noncomputable section
open MeasureTheory OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open scoped Classical Matrix RealInnerProductSpace

namespace Boost.Chord

def lengths (a b c p q r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let u := (b+c-p)/2
  let v := (c+a-q)/2
  let w := (a+b-r)/2
  !![a,w,v;w,b,u;v,u,c]

def data {X : Type} [MetricSpace X] (o a b c : X) := lengths
  (dist o a^2) (dist o b^2) (dist o c^2) (dist b c^2) (dist c a^2) (dist a b^2)

def dual (G : Matrix (Fin 3) (Fin 3) ℝ) (h : Fin 3 → ℝ) :=
  moment ((cols h)ᵀ * G.adjugate * cols h)

def test (G : Matrix (Fin 3) (Fin 3) ℝ) (v : ℝ) := ∀ h : Fin 3 → ℝ, (∀ i, 0 < h i) →
  G.det ^ 3 ≤ (3*Real.pi*(∑ i, h i)*(∏ i, h i)*v*(dual G h)^2)^2

def Axes : Prop := ∀ {X : Type} [MetricSpace X] (h : CATZero X) (T : ConeData X)
    (o z a b c : X) (t : ℝ), 0 < t → t < 1 →
    T.Opposite o z → T.Opposite (T.scale (1-t) a) (T.scale t b) →
    T.Parallel o z a → T.Parallel o z b → T.Parallel o z c →
    T.Parallel (T.scale (1-t) a) (T.scale t b) c →
    0 < (data o a b c).det →
    ∃ (f : E → X) (n A B C : E),
      (∀ u v, 0 ≤ ⟪n,u⟫ → 0 ≤ ⟪n,v⟫ → dist (f u) (f v) = dist u v) ∧
      0 ≤ ⟪n,A⟫ ∧ 0 ≤ ⟪n,B⟫ ∧ 0 ≤ ⟪n,C⟫ ∧ f 0 = o ∧ f A = a ∧ f B = b ∧ f C = c

def Fan : Prop := ∀ {X : Type} [MetricSpace X] (P : SpectralPlacementPrices ℚ X)
    (h : CATZero X) (T : ConeData X) (o z a b c : X) (t : ℝ), 0 < t → t < 1 →
    T.Opposite o z → T.Opposite (T.scale (1-t) a) (T.scale t b) →
    T.Parallel o z a → T.Parallel o z b → T.Parallel o z c →
    T.Parallel (T.scale (1-t) a) (T.scale t b) c →
    P.diagonal {o,a,b,c} ≤ 1 →
    test (data o a b c) (2 - (dist b c + dist c a + dist a b))

def Strong : Prop := ∀ {X : Type} [MetricSpace X] (P : SpectralPlacementPrices ℚ X)
    (h : CATZero X) (T : ConeData X) (a b c : X) (t : ℝ), 0 < t → t < 1 →
    P.diagonal {T.vertex,a,b,c} ≤ 1 →
    ∃ p q : ℝ, 0 ≤ p ∧ p ≤ dist b c ∧ 0 ≤ q ∧ q ≤ dist c a ∧
      p + q + dist a b ≤ 2 ∧
      (1-t)*q^2 + t*p^2 = t*(1-t)*dist a b^2 + dist (CATZero.segment h a b t) c^2 ∧
      test (lengths (T.normSq a) (T.normSq b) (T.normSq c) (p^2) (q^2) (dist a b^2))
        (2 - (p + q + dist a b))

end Boost.Chord
