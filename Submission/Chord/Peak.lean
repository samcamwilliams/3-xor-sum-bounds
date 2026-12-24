/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Guard

noncomputable section
namespace Boost.Chord

def high (e : ℝ) (i j : Leg) (u : Tilt) (w : Edge) :=
  j.t*(i.t-e-w.P)-u.left*(i.t-e-2*w.P)

structure Peak (e : ℝ) (i j k : Leg) (u : Tilt) (w : Edge) (C top : ℝ) : Prop where
  guard : Guard e i j k u ⟨w.B,top,0,0,w.K⟩ C
  mid : 2*w.P ≤ i.t-e
  height : u.M+u.left*(e+w.P)*(i.t-w.P) ≤ j.t*(i.t-e-w.P)*w.P
  safe : j.t*top < high e i j u w
  y : 0 ≤ w.Y
  z : 0 ≤ w.Z
  bonus : high e i j u w*w.Y+max (i.t-j.t) 0*top ≤ slope e i j k u w
  refund : high e i j u w*w.Z ≤ u.R

def Peaked : Prop := ∀ {e r s t C top : ℝ} {i j k : Leg} {u : Tilt} {w : Edge},
    Rule e i j k → Peak e i j k u w C top → Aim e i j k u r s t → ∃ b E v, Band e i j k u w r s t b E v

end Boost.Chord
