/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Measure
import Submission.Chord.Peak

noncomputable section
open scoped Classical
namespace Boost.Chord
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

structure Sane (g : ℝ) (x : Triple) : Prop where
  hx : 0 ≤ x.x
  hy : 0 ≤ x.y
  hz : 0 ≤ x.z
  h : x.sum ≤ g

def Clear (e g : ℝ) (i j k : Leg) (u : Tilt) (w : Edge) (l : Lamp) :=
  ∀ (x : Triple) (b E v : ℝ), Sane g x → 0 ≤ b → b ≤ w.B → 0 ≤ E → E ≤ u.L →
    0 ≤ v → v ≤ w.P → w.K*E ≤ v → clean e i j k w l (change i j k x) b E v

def Defense (e g : ℝ) (i j k : Leg) (u : Tilt) :=
  ∃ (w : Edge) (C : ℝ) (l : Lamp), (Guard e i j k u w C ∨ ∃ top, Peak e i j k u w C top) ∧
    l.shines ∧ (Rule e i j k → Clear e g i j k u w l)

def Reach (e g : ℝ) (i j k : Leg) :=
  ∃ p : Plan, g ≤ p.g ∧ Fit e i j k p ∧
    Defense e p.g k j i (hit0 p) ∧ Defense e p.g i j k (hit2 p) ∧
    Defense e p.g i k j (hit1 p i j k) ∧ Defense e p.g k i j (hit3 p i j k)

def Saved : Prop := ∀ {X : Type} [MetricSpace X] [CompleteSpace X]
  (P : SpectralPlacementPrices ℚ X) (h : CATZero X) (A B C : X)
  {e g : ℝ} {i j k : Leg}, Rule e i j k → (g ≤ 0 ∨ Reach e g i j k) →
  P.diagonal {A,B,C} ≤ 1 → dist B C ≤ i.s → dist C A ≤ j.s → dist A B ≤ k.s →
  ∃ o : X, i.m*dist o A^2+j.m*dist o B^2+k.m*dist o C^2 ≤ var e i j k-g

end Boost.Chord
