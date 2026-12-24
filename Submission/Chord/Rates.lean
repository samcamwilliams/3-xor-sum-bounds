/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Defend

noncomputable section
namespace Boost.Chord
open scoped Classical
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

structure Rates where
  a : ℕ
  b : ℕ
  c : ℕ
  l : ℕ
  m : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
  K : ℕ
  deriving Repr

structure Sound (h : Rates) : Prop where
  a : 0 < h.a
  b : 0 < h.b
  c : 0 < h.c
  bc : h.a < h.b+h.c
  ca : h.b < h.c+h.a
  ab : h.c < h.a+h.b
  u : 0 < h.u
  v : 0 < h.v
  w : 0 < h.w
  high : h.l+h.m < h.K

def sides (x y z : ℝ) := 1-y*z/((x+y)*(x+z))

structure Pattern where
  e : ℝ
  i : Leg
  j : Leg
  k : Leg

def measures (a b c x y : ℝ) : Pattern :=
  let p := sides x y 1
  let q := sides y 1 x
  let r := sides 1 x y
  let e := p+q+r-2
  let d := 2*p-e
  let f := 2*q-e
  let t := 2*r-e
  let N := a*d+b*f+c*t
  let M := (a+b+c)/2
  ⟨e,⟨p,d,a*d/N,(M-a)/N⟩,⟨q,f,b*f/N,(M-b)/N⟩,⟨r,t,c*t/N,(M-c)/N⟩⟩

def slack (l m u v w K eps : ℝ) (i j k : Leg) :=
  let A := K-(l*j.s+m*k.s)
  let W := u^2/i.m+v^2/j.m+w^2/k.m
  eps*(2*A+eps)/W

def localize (h : Rates) (x y eps : ℝ) :=
  let b := measures h.a h.b h.c x y
  Reach b.e (slack h.l h.m h.u h.v h.w h.K eps b.i b.j b.k) b.i b.j b.k

def savedBy (l m u v w K : ℝ) (d : Pattern) :=
  let A := K-(l*d.j.s+m*d.k.s)
  let W := u^2/d.i.m+v^2/d.j.m+w^2/d.k.m
  var d.e d.i d.j d.k - A^2/W

def near (h : Rates) (x y : ℝ) :=
  let d := measures h.a h.b h.c x y
  Reach d.e (savedBy h.l h.m h.u h.v h.w h.K d) d.i d.j d.k

def poly (h : Rates) (eps x y z : ℝ) :=
  let u := x+y+z
  let d := (y+z)*(x+z)*(x+y)
  let a := u*(y+z)-y*z
  let b := u*(x+z)-x*z
  let c := u*(x+y)-x*y
  let i := 2*x*a
  let j := 2*y*b
  let k := 2*z*c
  let m := h.a*i+h.b*j+h.c*k
  let r := a*b*c
  let g := (h.K+eps)*d-h.l*u*y*(x+z)-h.m*u*z*(x+y)
  let l := j*k*(h.u:ℝ)^2*h.b*h.c+k*i*(h.v:ℝ)^2*h.c*h.a+i*j*(h.w:ℝ)^2*h.a*h.b
  let q := 2*(b*c*u^2*x*(y+z)^2*h.b*h.c+c*a*u^2*y*(x+z)^2*h.c*h.a+
    a*b*u^2*z*(x+y)^2*h.a*h.b)-r*(2*x*y*z)*(((h.a:ℝ)+h.b+h.c)^2-
      2*((h.a:ℝ)^2+(h.b:ℝ)^2+(h.c:ℝ)^2))
  4*((h.a:ℝ)*h.b*h.c)*m*r*g^2-l*q

def Coupon (h : Rates) := ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
  (∃ eps : ℝ, 0 ≤ poly h eps x y z ∧ (eps = 0 ∨ localize h (x/z) (y/z) eps)) ∨
    near h (x/z) (y/z)

def Placed : Prop := ∀ {h : Rates}, Sound h → Coupon h →
  ∀ {X : Type} [MetricSpace X] [CompleteSpace X] (P : SpectralPlacementPrices ℚ X)
    (hX : CATZero X) (A B C : X), P.diagonal {A,B,C} ≤ 1 →
    dist B C < 1 → dist C A < 1 → dist A B < 1 →
    (∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      4*(y*z*dist B C+z*x*dist C A+x*y*dist A B) ≤ (x+y+z)^2) →
    ∃ o : X, h.l*dist C A+h.m*dist A B +
      (h.u*dist o A+h.v*dist o B+h.w*dist o C) ≤ h.K

end Boost.Chord
