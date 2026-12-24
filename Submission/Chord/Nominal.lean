/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Guard

noncomputable section
namespace Boost.Chord

def spine (e : ℝ) (i j k : Leg) := i.s^2 - e*i.t*(j.t+k.t)^2/(4*j.t*k.t)

def norm (e : ℝ) (i j k : Leg) :=
  let p := spine e i j k
  let q := spine e j k i
  let r := spine e k i j
  j.m^2*r+k.m^2*q+j.m*k.m*(q+r-p)+e*j.t*k.t/(4*i.t)

def area (e : ℝ) (i j k : Leg) :=
  let p := spine e i j k
  let q := spine e j k i
  let r := spine e k i j
  p*q-(p+q-r)^2/4

def vol (e : ℝ) (i j k : Leg) := e*i.t*j.t*k.t*i.f^2*area e i j k

def Nominal : Prop := ∀ {e : ℝ} {i j k : Leg}, Rule e i j k →
  let r := norm e i j k
  let s := norm e j k i
  let t := norm e k i j
  r = nom e (var e i j k) i j k ∧
  det3 r s t ((s+t-(i.s-e)^2)/2) ((t+r-j.s^2)/2) ((r+s-k.s^2)/2) = vol e i j k

structure Triple where
  x : ℝ
  y : ℝ
  z : ℝ

def Triple.sum (u : Triple) := u.x+u.y+u.z
def Triple.dot (u v : Triple) := u.x*v.x+u.y*v.y+u.z*v.z
def Triple.add (u v : Triple) : Triple := ⟨u.x+v.x,u.y+v.y,u.z+v.z⟩
def Triple.half (u : Triple) : Triple := ⟨u.x/2,u.y/2,u.z/2⟩
def Triple.nbr (u : Triple) : Triple := ⟨u.y+u.z,u.z+u.x,u.x+u.y⟩
def Triple.cross (u : Triple) : Triple := ⟨u.y*u.z,u.z*u.x,u.x*u.y⟩
def Triple.hadamard (u v : Triple) : Triple := ⟨u.x*v.x,u.y*v.y,u.z*v.z⟩
def Triple.sub (u v : Triple) : Triple := ⟨u.x-v.x,u.y-v.y,u.z-v.z⟩
def Triple.polar (u v : Triple) : Triple := ⟨u.y*v.z+u.z*v.y,u.z*v.x+u.x*v.z,u.x*v.y+u.y*v.x⟩
def Triple.twice (u : Triple) : Triple := ⟨2*u.x,2*u.y,2*u.z⟩
def Triple.third (u : Triple) : Triple := ⟨u.x/3,u.y/3,u.z/3⟩

def cofDiag (r a : Triple) := r.cross.sub (a.hadamard a)
def cofOff (r a : Triple) := a.cross.sub (r.hadamard a)
def cofDot (r a l m : Triple) := (cofDiag r a).dot l + (cofOff r a).dot m
def discr (r a : Triple) := det3 r.x r.y r.z a.x a.y a.z

def gradD (r a : Triple) := (cofDiag r a).add (cofOff r a).nbr
def halfS (r a l m : Triple) := ((a.polar m).sub (r.hadamard m)).sub (a.hadamard l).twice
def gradS (r a l m : Triple) := ((r.polar l).sub (a.hadamard m)).add (halfS r a l m).nbr.half

def moveD (r a h : Triple) :=
  ((cofOff r a).twice.add ((a.polar h).sub (r.hadamard h))).add h.cross.third.twice
def moveS (r a l m h : Triple) := halfS r (a.add h.half) l m

def Shifts : Prop := ∀ r a l m y h : Triple,
  let b := y.nbr.half
  let f := r.add y.half
  let g := a.add b.half
  let d := r.add y
  let c := a.add b
  discr d (c.add h) = discr r a + (gradD f g).dot y + (moveD d c h).dot h ∧
  cofDot d (c.add h) l m = cofDot r a l m + (gradS f g l m).dot y + (moveS d c l m h).dot h

end Boost.Chord
