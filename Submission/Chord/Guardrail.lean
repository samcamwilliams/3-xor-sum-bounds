/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.QNet
import Submission.Chord.Radial

namespace Boost.Chord.Mirror

noncomputable section

def FitData.actual (t : FitData) (x y : ℝ) : ℝ :=
  let c := signedUnits
  c t.base + x * (c t.X + c t.XX*x + c t.XY*y) + y * (c t.Y + c t.YY*y)

def FitData.form (t : FitData) (x y z : ℝ) : ℝ :=
  (t.base:ℝ)*z^2 + x * (t.X*z + t.XX*x + t.XY*y) + y * (t.Y*z + t.YY*y)

def road (h : Rates) (o : Origin) (v : FitData) (a b c d : ℤ) :=
  ∀ s t u : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤ u →
  let N := s+t+u
  let A := a*t + c*u
  let B := b*t + d*u
  let x := (o.a:ℝ)*N + A
  let y := (o.b:ℝ)*N + B
  let z := (scale:ℝ)*N
  0 ≤ 2*x*y*z*poly h 0 x y z * (scale*z^2) + gain h x y z * v.form A B z

end
end Boost.Chord.Mirror
