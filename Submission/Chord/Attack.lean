/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Scene

noncomputable section
namespace Boost.Chord

structure Plan where
  g : ℝ
  h : ℝ
  da : ℝ
  db : ℝ
  dc : ℝ
  sec : ℝ
  M : ℝ
  L0 : ℝ
  L1 : ℝ
  L2 : ℝ

structure Fit (e : ℝ) (i j k : Leg) (p : Plan) : Prop where
  g : 0 < p.g
  h : 0 < p.h
  hg : p.h < p.g
  da : 0 < p.da
  db : 0 < p.db
  dc : 0 < p.dc
  hi : p.dc < j.t
  hj : p.db < k.t
  hk : p.da < j.t
  ord : j.f ≤ k.f
  ord' : k.f ≤ i.f
  pos : p.g < j.f^2*i.t*j.t*k.t*e
  split : 2*(p.g-p.h) ≤ (p.da*i.f+p.dc*k.f)*
    (j.f*i.t*k.t*e-(p.h+(p.g-p.h)*(j.f/k.f)^2)/(j.f*j.t))
  sec : 2*p.sec ≤ k.f*i.t*j.t*e-p.g*k.f/(j.f^2*k.t)
  M : 2*(p.h/j.f-p.db*p.sec) ≤ p.M*j.m
  L0 : p.g ≤ p.L0*j.t*k.t*i.f^2
  L1 : p.h ≤ p.L1*i.t*k.t*j.f^2
  L2 : p.g ≤ p.L2*i.t*j.t*k.f^2

structure Tilt where
  left : ℝ
  right : ℝ
  M : ℝ
  R : ℝ
  L : ℝ
  ordered : Bool

def hit0 (p : Plan) : Tilt := ⟨p.da,0,0,0,p.L0,false⟩
def hit2 (p : Plan) : Tilt := ⟨p.dc,0,0,0,p.L2,false⟩
def hit1 (p : Plan) (i j k : Leg) : Tilt := ⟨p.db,0,p.M,2*i.t*k.t*j.f/j.m,p.L1,true⟩
def hit3 (p : Plan) (i j k : Leg) : Tilt := ⟨0,p.db,p.M,2*i.t*k.t*j.f/j.m,p.L1,true⟩

structure Shot (e : ℝ) (i j k : Leg) (u : Tilt) (r s t a b d : ℝ) : Prop where
  nonneg : 0 ≤ a
  side : a ≤ i.s
  nonneg' : 0 ≤ b
  side' : b ≤ j.s
  base : 0 ≤ d
  below : d ≤ k.s
  cut : k.s^2-d^2 ≤ u.L
  order : u.ordered = true → b ≤ a
  peri : e ≤ a+b+(k.s-d)
  chord : (j.t-u.left)*a*(2*i.s-a)+(i.t-u.right)*b*(2*j.s-b) <
    i.t*j.t*(e-(k.s^2-d^2)/k.t)+u.M-u.R*(k.s^2-d^2)
  price : test (lengths r s t ((i.s-a)^2) ((j.s-b)^2) (d^2)) (a+b-e+(k.s-d))

def Aim (e : ℝ) (i j k : Leg) (u : Tilt) (r s t : ℝ) :=
  ∃ a b d, Shot e i j k u r s t a b d

def Attack : Prop := ∀ {e Q : ℝ} {i j k : Leg} {a b c : Tip} {p : Plan}, Rule e i j k →
  Scene e Q i j k a b c → Fit e i j k p → var e i j k - Q < p.g →
    Aim e k j i (hit0 p) c.r b.r a.r ∨ Aim e i j k (hit2 p) a.r b.r c.r ∨
    Aim e i k j (hit1 p i j k) a.r c.r b.r ∨ Aim e k i j (hit3 p i j k) c.r a.r b.r

def Flip : Prop := ∀ r s t p q d v : ℝ, test (lengths r s t p q d) v →
  test (lengths s r t q p d) v

def det3 (r s t a b c : ℝ) := r*s*t+2*a*b*c-r*a*a-s*b*b-t*c*c

def dot3 (r s t a b c l m n u v w : ℝ) :=
  (s*t-a*a)*l+(r*t-b*b)*m+(r*s-c*c)*n+
  (b*c-r*a)*u+(a*c-s*b)*v+(a*b-t*c)*w

def mu (h x y : ℝ) := (1+x/h+y/h+2*(x/h)*(y/h))/(10*x*y)
def nu (h x : ℝ) := (1+x/h+(x/h)*(x/h))/(10*x*x)

def dual3 (r s t a b c x y z : ℝ) :=
  let h := x+y+z
  dot3 r s t a b c (nu h x) (nu h y) (nu h z) (mu h y z) (mu h x z) (mu h x y)

def Scalar : Prop := ∀ {r s t p q d v x y z : ℝ}, 0 < x → 0 < y → 0 < z →
  test (lengths r s t p q d) v →
  let a := (s+t-p)/2
  let b := (t+r-q)/2
  let c := (r+s-d)/2
  (det3 r s t a b c)^3 ≤ (3*Real.pi*(x+y+z)*(x*y*z)*v*(dual3 r s t a b c x y z)^2)^2

end Boost.Chord
