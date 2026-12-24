/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Tests

noncomputable section
open scoped Classical
namespace Boost.Chord
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

structure Leg where
  s : ℝ
  t : ℝ
  m : ℝ
  f : ℝ

structure Rule (e : ℝ) (i j k : Leg) : Prop where
  pos : 0 < e
  total : e = i.s+j.s+k.s-2
  cap : i.m+j.m+k.m = 1
  ti : i.t = 2*i.s-e
  tj : j.t = 2*j.s-e
  tk : k.t = 2*k.s-e
  ui : 0 < i.t
  uj : 0 < j.t
  uk : 0 < k.t
  mi : i.m = i.t*(j.f+k.f)
  mj : j.m = j.t*(i.f+k.f)
  mk' : k.m = k.t*(i.f+j.f)
  fi : 0 < i.f
  fj : 0 < j.f
  fk : 0 < k.f

def var (e : ℝ) (i j k : Leg) : ℝ := j.m*k.m*i.s^2+k.m*i.m*j.s^2+i.m*j.m*k.s^2 -
  e*i.t*j.t*k.t*(i.f*j.f+j.f*k.f+k.f*i.f)

def nom (e V : ℝ) (i j k : Leg) := j.m*k.s^2+k.m*j.s^2-V-i.f*j.t*k.t*e

structure Tip where
  r : ℝ
  d : ℝ
  D : ℝ
  E : ℝ
  U : ℝ
  x : ℝ

structure Res (e Q : ℝ) (i j k : Leg) (a b c : Tip) : Prop where
  d0 : 0 ≤ a.d
  ds : a.d ≤ i.s
  dd : 2*a.D = j.m*c.d^2+k.m*b.d^2-Q-a.r
  loss : a.E = i.s^2-a.d^2
  gap : a.U = j.t*b.D+k.t*c.D-i.m*j.t*k.t*(e-a.E/i.t-b.E/j.t-c.E/k.t)/2
  cost : a.x = i.f*a.U+j.t*k.t*i.f^2*a.E

def Probe (a b c : Tip) (m : ℝ) : Prop := ∀ u v : ℝ, 0 < u → 0 < v →
  ∃ p q : ℝ, 0 ≤ p ∧ p ≤ a.d ∧ 0 ≤ q ∧ q ≤ b.d ∧ p+q+c.d ≤ 2 ∧
    m*(u*(b.d^2-q^2)+v*(a.d^2-p^2)) ≤ 2*(u*a.D+v*b.D) ∧
    test (lengths a.r b.r c.r (p^2) (q^2) (c.d^2)) (2-(p+q+c.d))

structure Scene (e Q : ℝ) (i j k : Leg) (a b c : Tip) : Prop where
  avg : Q = i.m*a.r+j.m*b.r+k.m*c.r
  ri : Res e Q i j k a b c
  rj : Res e Q j k i b c a
  rk : Res e Q k i j c a b
  pi : Probe b c a i.m
  pj : Probe c a b j.m
  pk : Probe a b c k.m

def Scenic : Prop := ∀ {X : Type} [MetricSpace X] [CompleteSpace X]
  (P : SpectralPlacementPrices ℚ X) (h : CATZero X) (A B C : X)
  {e : ℝ} {i j k : Leg}, Rule e i j k →
  P.diagonal {A,B,C} ≤ 1 → dist B C ≤ i.s → dist C A ≤ j.s → dist A B ≤ k.s →
  ∃ (o : X) (Q : ℝ) (a b c : Tip), a.r = dist o A^2 ∧ b.r = dist o B^2 ∧
    c.r = dist o C^2 ∧ Scene e Q i j k a b c

def Valid : Prop := ∀ {e Q : ℝ} {i j k : Leg} {a b c : Tip}, Rule e i j k →
  Scene e Q i j k a b c → 0 ≤ a.U ∧ 0 ≤ b.U ∧ 0 ≤ c.U ∧
    var e i j k-Q = a.x+b.x+c.x ∧
    a.r = nom e (var e i j k) i j k + (a.x+b.x+c.x) + (a.x/i.f-b.x/j.f-c.x/k.f)/i.t ∧
    b.r = nom e (var e i j k) j k i + (a.x+b.x+c.x) + (b.x/j.f-c.x/k.f-a.x/i.f)/j.t ∧
    c.r = nom e (var e i j k) k i j + (a.x+b.x+c.x) + (c.x/k.f-a.x/i.f-b.x/j.f)/k.t

end Boost.Chord
