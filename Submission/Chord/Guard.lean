/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Attack

noncomputable section
namespace Boost.Chord

structure Edge where
  B : ℝ
  P : ℝ
  Y : ℝ
  Z : ℝ
  K : ℝ

def ground (e : ℝ) (k : Leg) (u : Tilt) := e-u.L/k.t
def debt (e : ℝ) (i : Leg) (u : Tilt) := u.M+u.left*e*i.t
def fence (e : ℝ) (i j : Leg) (u : Tilt) (w : Edge) :=
  i.t*j.t-j.t*(e+w.P)-u.left*(i.t-e)-max (i.t-j.t) 0*w.B
def slope (e : ℝ) (i j k : Leg) (u : Tilt) (w : Edge) :=
  (i.t+j.t)*(ground e k u-w.B)-2*u.right*j.s

structure Guard (e : ℝ) (i j k : Leg) (u : Tilt) (w : Edge) (C : ℝ) : Prop where
  l : 0 ≤ u.left
  r : 0 ≤ u.right
  ltL : u.left < j.t
  ltR : u.right < i.t
  big : e ≤ i.t
  nn : 0 ≤ u.R
  c : 0 < C
  limA : i.t*j.t*e+u.M ≤ C*((j.t-u.left)*i.s)
  limB : i.t*j.t*e+u.M ≤ C*((i.t-u.right)*j.s)
  guard : max i.t j.t*C+u.left*(i.t-e) < i.t*j.t
  kpos : 0 ≤ w.K
  lower : 0 < 2*k.s-u.L/k.s
  kval : w.K ≤ 1/k.t-1/(2*k.s-u.L/k.s)
  z : 0 < ground e k u
  b : 0 < w.B
  bound : if u.ordered then
      2*u.right*j.s ≤ (i.t+j.t)*(ground e k u/2-w.B) ∧
      debt e i u ≤ slope e i j k u w*w.B
    else u.right = 0 ∧ u.M = 0 ∧ 2*u.left*i.s ≤ (i.t+j.t)*w.B
  p : 0 < w.P
  y : 0 ≤ w.Y
  zeta : 0 ≤ w.Z
  safe : j.t*(C-ground e k u) < fence e i j u w
  height : debt e i u ≤ fence e i j u w*w.P
  steal : fence e i j u w*w.Y ≤ slope e i j k u w
  refund : fence e i j u w*w.Z ≤ u.R

structure Band (e : ℝ) (i j k : Leg) (u : Tilt) (w : Edge) (r s t b E v : ℝ) : Prop where
  blo : 0 ≤ b
  bhi : b ≤ w.B
  elo : 0 ≤ E
  ehi : E ≤ u.L
  vlo : 0 ≤ v
  vhi : v ≤ w.P
  min : w.K*E ≤ v
  max : v+w.Y*b+w.Z*E ≤ w.P
  price : ∃ y, 0 ≤ y ∧ y ≤ v-w.K*E ∧ test
    (lengths r s t ((i.s-e-(v-E/k.t-b))^2) ((j.s-b)^2) (k.s^2-E)) y

def Guarded : Prop := ∀ {e r s t C : ℝ} {i j k : Leg} {u : Tilt} {w : Edge},
    Rule e i j k → Guard e i j k u w C → Aim e i j k u r s t → ∃ b E v, Band e i j k u w r s t b E v

end Boost.Chord
