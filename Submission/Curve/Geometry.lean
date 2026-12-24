/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.OAI.Geometry.HyperbolicGroups.CATZeroFurther
import Submission.OAI.LinearAlgebra.SpectralBooks.IntersectingSubmodularity
import Submission.OAI.LinearAlgebra.SpectralBooks.DiagonalMonotonicity
import Submission.OAI.LinearAlgebra.SpectralBooks.JointConvexity
import Submission.OAI.LinearAlgebra.SpectralBooks.TriangleSemiperimeter
import Submission.OAI.LinearAlgebra.SpectralBooks.PriceBlowup

noncomputable section
open scoped Classical
namespace Boost.Curve
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

variable {X : Type} [MetricSpace X]

def ConePrice : Prop := ∀ {X : Type} [MetricSpace X] (P : SpectralPlacementPrices ℚ X)
    (h : CATZero X) (o : X), ∃ Q : SpectralPlacementPrices ℚ (TangentCone h o),
    ∀ a b c : X, Q.diagonal {TangentCone.log h o a, TangentCone.log h o b,
      TangentCone.log h o c} ≤ P.diagonal {a,b,c}

def Flat : Prop := ∀ {X : Type} [MetricSpace X] (P : SpectralPlacementPrices ℚ X)
    (h : CATZero X) (T : ConeData X) (c d x : X), T.Opposite c d → T.Parallel c d x →
    ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t →
    dist (T.scale s c) x + dist (T.scale t d) x + dist (T.scale s c) (T.scale t d) ≤
      2 * P.diagonal {T.scale s c,T.scale t d,x}

def Chord : Prop := ∀ {X : Type} [MetricSpace X] (P : SpectralPlacementPrices ℚ X)
    (h : CATZero X) (a b c : X) (t : ℝ), 0 < t → t < 1 →
    ∃ p q : ℝ, 0 ≤ p ∧ p ≤ dist a c ∧ 0 ≤ q ∧ q ≤ dist b c ∧
      p + q + dist a b ≤ 2 * P.diagonal {a,b,c} ∧
      (1-t)*p^2 + t*q^2 = t*(1-t)*dist a b^2 + dist (CATZero.segment h a b t) c^2

def Center : Prop := ∀ {X : Type} [MetricSpace X] [CompleteSpace X] (h : CATZero X)
    (a b c : X) (l m n : ℝ), 0 < l → 0 < m → 0 < n → l + m + n = 1 →
    ∃ o : X, ∀ v : TangentCone h o,
      l * (TangentCone.coneData h o).pairing v (TangentCone.log h o a) +
      m * (TangentCone.coneData h o).pairing v (TangentCone.log h o b) +
      n * (TangentCone.coneData h o).pairing v (TangentCone.log h o c) ≤ 0

def Variance : Prop := ∀ {X : Type} [MetricSpace X] [CompleteSpace X]
    (P : SpectralPlacementPrices ℚ X) (h : CATZero X) (a b c : X)
    (x y z e u v w l m n i j k : ℝ),
    P.diagonal {a,b,c} ≤ 1 → dist b c ≤ x → dist c a ≤ y → dist a b ≤ z →
    x ≤ 1 → y ≤ 1 → z ≤ 1 → e = x+y+z-2 → 0 < e →
    u = 2*x-e → v = 2*y-e → w = 2*z-e →
    0 < l → 0 < m → 0 < n → l+m+n = 1 →
    l = i*u → m = j*v → n = k*w → i ≤ j+k → j ≤ i+k → k ≤ i+j →
    ∃ o : X, l * dist o a ^ 2 + m * dist o b ^ 2 + n * dist o c ^ 2 ≤
      m*n*x^2 + n*l*y^2 + l*m*z^2 - e*u*v*w/4*((i+j+k)^2 - 2*(i^2+j^2+k^2))

end Boost.Curve
