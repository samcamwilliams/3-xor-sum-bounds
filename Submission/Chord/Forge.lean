/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Defend

noncomputable section
namespace Boost.Chord

structure Prongs where
  g : ℝ
  P : ℝ
  Q : ℝ

def deploy (e : ℝ) (i j k : Leg) (z : Prongs) (u : Triple) : Plan :=
  let A := (e+z.P)*(i.t-z.P)
  let C := (e+z.Q)*(k.t-z.Q)
  let p := z.P*(i.t-e-z.P)
  let q := z.Q*(k.t-e-z.Q)
  let dc := j.t*p/A
  let da := j.t*q/C
  let M := i.t*q
  let db := (k.t*p-M)/A
  let sec := (k.f*i.t*j.t*e-z.g*k.f/(j.f^2*k.t))/2
  let h := j.f*(M*j.m/2+db*sec)
  ⟨z.g,h,da,db,dc,sec,M,u.x,u.y,u.z⟩

def bonus (e : ℝ) (i j k : Leg) (p : Plan) :=
  (p.da*i.f+p.dc*k.f)*(j.f*i.t*k.t*e-(p.h+(p.g-p.h)*(j.f/k.f)^2)/(j.f*j.t))-2*(p.g-p.h)

structure Live (e : ℝ) (i j k : Leg) (z : Prongs) (p : Plan) : Prop where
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
  L0 : p.g ≤ p.L0*j.t*k.t*i.f^2
  L1 : p.h ≤ p.L1*i.t*k.t*j.f^2
  L2 : p.g ≤ p.L2*i.t*j.t*k.f^2
  a : 0 < (e+z.P)*(i.t-z.P)
  c : 0 < (e+z.Q)*(k.t-z.Q)
  b : 0 < j.f

structure Sufficient (e : ℝ) (i j k : Leg) (u : Tilt) (w : Edge) (top : ℝ) : Prop where
  mid : 2*w.P ≤ i.t-e
  safe : j.t*top < high e i j u w
  y : 0 ≤ w.Y
  z : 0 ≤ w.Z
  bonus : high e i j u w*w.Y+max (i.t-j.t) 0*top ≤ slope e i j k u w
  refund : high e i j u w*w.Z ≤ u.R

def Raise (e : ℝ) (i j : Leg) (u : Tilt) (P : ℝ) :=
  u.M+u.left*(e+P)*(i.t-P) ≤ j.t*(i.t-e-P)*P

def Opened (e g : ℝ) (i j k : Leg) (u : Tilt) (P : ℝ) :=
  Raise e i j u P → Defense e g i j k u

theorem openCase {e g C top : ℝ} {i j k : Leg} {u : Tilt} {w : Edge} {l : Lamp}
    (hg : Guard e i j k u ⟨w.B,top,0,0,w.K⟩ C) (hs : Sufficient e i j k u w top)
    (hl : l.shines) (hc : Rule e i j k → Clear e g i j k u w l) : Opened e g i j k u w.P := by
  intro price
  exact ⟨w,C,l,.inr ⟨top,hg,hs.mid,price,hs.safe,hs.y,hs.z,hs.bonus,hs.refund⟩,hl,hc⟩

theorem forge {e g : ℝ} {i j k : Leg} {z : Prongs} {u : Triple}
    (hg : g ≤ z.g) :
    let p := deploy e i j k z u
    Live e i j k z p → 0 < bonus e i j k p →
    Opened e p.g k j i (hit0 p) z.Q → Opened e p.g i j k (hit2 p) z.P →
    Opened e p.g i k j (hit1 p i j k) z.P → Opened e p.g k i j (hit3 p i j k) z.Q →
    Reach e g i j k := by
  intro p ok surplus first second third fourth
  refine ⟨p,hg,⟨ok.g,ok.h,ok.hg,ok.da,ok.db,ok.dc,ok.hi,ok.hj,ok.hk,ok.ord,ok.ord',ok.pos,
    (sub_pos.mp surplus).le,?_,?_,ok.L0,ok.L1,ok.L2⟩,first ?_,second ?_,third ?_,fourth ?_⟩
  · apply le_of_eq
    change 2*((k.f*i.t*j.t*e-z.g*k.f/(j.f^2*k.t))/2) = _
    change _ = k.f*i.t*j.t*e-z.g*k.f/(j.f^2*k.t)
    ring
  · rw [show p.h = j.f*(p.M*j.m/2+p.db*p.sec) by rfl, mul_div_cancel_left₀ _ ok.b.ne']
    apply le_of_eq
    ring
  · dsimp only [Raise, hit0, p, deploy]
    rw [mul_assoc (_ / _), div_mul_cancel₀ _ ok.c.ne']
    apply le_of_eq
    ring
  · dsimp only [Raise, hit2, p, deploy]
    rw [mul_assoc (_ / _), div_mul_cancel₀ _ ok.a.ne']
    apply le_of_eq
    ring
  · dsimp only [Raise, hit1, p, deploy]
    rw [mul_assoc (_ / _), div_mul_cancel₀ _ ok.a.ne']
    apply le_of_eq
    ring
  · dsimp only [Raise, hit3, p, deploy]
    apply le_of_eq
    ring

end Boost.Chord
