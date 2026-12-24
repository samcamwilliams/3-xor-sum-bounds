/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Nominal
import Submission.Chord.Quad
import Submission.Chord.Cell

namespace Boost.Chord.Mirror

def signedNumbered (n : ℤ) : Box := ⟨n,n,true⟩
noncomputable def signedUnits (n : ℤ) : ℝ := (n : ℝ) / scale
theorem signedUnits_mem (n : ℤ) : (signedNumbered n).mem (signedUnits n) :=
  any_value (signedNumbered n) le_rfl

structure Origin where
  a : ℕ
  b : ℕ
  deriving Repr

def Origin.pad (o : Origin) (c : Cell) : Pad :=
  ⟨c.hor-numbered o.a,c.vert-numbered o.b⟩

def Origin.xquad (o : Origin) (c : Cell) : Quad :=
  ⟨numbered o.a,.const 1,.const 0,⟨numbered o.a,1,0,c.hor⟩⟩

def Origin.yquad (o : Origin) (c : Cell) : Quad :=
  ⟨numbered o.b,.const 0,.const 1,⟨numbered o.b,0,1,c.vert⟩⟩

open Box in
theorem Origin.valid (o : Origin) {c : Cell} {x y : ℝ} (hc : c.holds x y) :
    ∃ X Y : ℝ, Tile (o.pad c) X Y ∧ Quad.mem X Y (o.xquad c) x ∧ Quad.mem X Y (o.yquad c) y := by
  let X := x-units o.a
  let Y := y-units o.b
  have hx := (coord_mem c.L).between (coord_mem c.R) hc.1 hc.2.1
  have hy := (coord_mem c.U).between (coord_mem c.V) hc.2.2.1 hc.2.2.2
  have ha := units_mem o.a
  have hb := units_mem o.b
  have tile : Tile (o.pad c) X Y := ⟨hx.sub ha,hy.sub hb⟩
  have ex : units o.a + X*1 + Y*0 = x := by unfold X; ring
  have ey : units o.b + X*0 + Y*1 = y := by unfold Y; ring
  exact ⟨X,Y,tile,
    ⟨⟨hx,fun _ => ⟨_,_,_,ha,one_mem,zero_mem,ex⟩⟩,
      fun _ _ => ⟨_,_,_,ha,tile.const one_mem,tile.const zero_mem,ex⟩⟩,
    ⟨⟨hy,fun _ => ⟨_,_,_,hb,zero_mem,one_mem,ey⟩⟩,
      fun _ _ => ⟨_,_,_,hb,tile.const zero_mem,tile.const one_mem,ey⟩⟩⟩

end Boost.Chord.Mirror

namespace Boost.Chord.Tile

variable {pad : Pad} {X Y u v : ℝ} {a b : Quad} (t : Tile pad X Y)
include t

theorem qadd (ha : Quad.mem X Y a u) (hb : Quad.mem X Y b v) :
    Quad.mem X Y (.add pad a b) (u+v) := ha.add hb t

theorem qsub (ha : Quad.mem X Y a u) (hb : Quad.mem X Y b v) :
    Quad.mem X Y (.sub pad a b) (u-v) := ha.sub hb t

theorem qmul (ha : Quad.mem X Y a u) (hb : Quad.mem X Y b v) :
    Quad.mem X Y (.mul pad a b) (u*v) := ha.mul hb t

theorem qdiv (ha : Quad.mem X Y a u) (hb : Quad.mem X Y b v) :
    Quad.mem X Y (.div pad a b) (u/v) := ha.div hb t

theorem qsq (ha : Quad.mem X Y a u) : Quad.mem X Y (.mul pad a a) (u^2) := ha.sq t

end Boost.Chord.Tile

noncomputable section
namespace Boost.Chord

private def diagSq (p q r b c H x : ℝ) :=
  b^2*r+c^2*q+b*c*(q+r-p)+H*x^2

private theorem det_translate (u v w p q r : ℝ) :
    det3 u v w ((v+w-p)/2) ((w+u-q)/2) ((u+v-r)/2) =
    det3 u r q ((r+q-p)/2) ((w-u-q)/2) ((v-u-r)/2) := by
  unfold det3
  ring

private theorem det_shear (u v w a b c l m : ℝ) :
    det3 u v w a b c = det3 (u+2*l*c+2*m*b+l^2*v+m^2*w+2*l*m*a)
      v w a (b+l*a+m*w) (c+l*v+m*a) := by
  unfold det3
  ring

private theorem det_height (p q r H u v w : ℝ) :
    det3 (H*u^2) (r+H*v^2) (q+H*w^2) ((r+q-p)/2+H*v*w) (H*u*w) (H*u*v) =
    H*u^2*(p*q-(p+q-r)^2/4) := by
  unfold det3
  ring

set_option maxHeartbeats 1200000 in
private theorem det_diagSq (p q r H a b c x y z : ℝ) (cap : a+b+c = 1) :
    let u := diagSq p q r b c H x
    let v := diagSq q r p c a H y
    let w := diagSq r p q a b H z
    det3 u v w ((v+w-(p+H*(y-z)^2))/2) ((w+u-(q+H*(z+x)^2))/2)
      ((u+v-(r+H*(x+y)^2))/2) = H*(-(a*x)+b*y+c*z)^2*(p*q-(p+q-r)^2/4) := by
  have ha : a = 1-b-c := by linarith only [cap]
  subst a
  dsimp only [diagSq]
  rw [det_translate, det_shear _ _ _ _ _ _ b c, ← det_height p q r H _ (x+y) (z+x)]
  congr 1 <;> ring

set_option maxHeartbeats 800000 in
private theorem nom_diagSq (p q r H a b c x y z f g h : ℝ) (cap : a+b+c = 1)
    (ha : a*x = g+h) (hb : b*y = f+h) (hc : c*z = f+g) :
    diagSq p q r b c H x = b*(r+H*(x+y)^2)+c*(q+H*(z+x)^2)-
      (b*c*(p+H*(y+z)^2)+c*a*(q+H*(z+x)^2)+a*b*(r+H*(x+y)^2)-
        4*H*(f*g+g*h+h*f))-4*H*f*x := by
  have hx : (b+c)*x = x-(g+h) := by linear_combination x*cap - ha
  have hh : x^2 = ((b+c)*x)^2+2*((b+c)*x)*(b*y+c*z)+(b*y-c*z)^2+
      4*(f*g+g*h+h*f)-4*f*x := by
    rw [hx, hb, hc]
    ring
  unfold diagSq
  rw [show a = 1-b-c by linarith only [cap]]
  linear_combination H*hh

private theorem spine_add (e H : ℝ) (i j k : Leg) (hj : 0 < j.t) (hk : 0 < k.t)
    (hH : 4*H = e*i.t*j.t*k.t) : i.s^2 = spine e i j k + H*(1/j.t+1/k.t)^2 := by
  unfold spine
  rw [show H = e*i.t*j.t*k.t/4 by linarith only [hH]]
  field_simp
  ring

private theorem diag_eq (e H : ℝ) (i j k : Leg) (hi : 0 < i.t)
    (hH : 4*H = e*i.t*j.t*k.t) : norm e i j k =
    diagSq (spine e i j k) (spine e j k i) (spine e k i j) j.m k.m H (1/i.t) := by
  unfold norm diagSq
  rw [show H = e*i.t*j.t*k.t/4 by linarith only [hH]]
  field_simp

theorem nominal : Nominal := by
  intro e i j k rule
  let H := e*i.t*j.t*k.t/4
  have hH : 4*H = e*i.t*j.t*k.t := by unfold H; ring
  have hJ : 4*H = e*j.t*k.t*i.t := by rw [hH]; ring
  have hK : 4*H = e*k.t*i.t*j.t := by rw [hH]; ring
  have hp := spine_add e H i j k rule.uj rule.uk hH
  have hq := spine_add e H j k i rule.uk rule.ui hJ
  have hr := spine_add e H k i j rule.ui rule.uj hK
  have hi := rule.ui
  have hj := rule.uj
  have hk := rule.uk
  have ha : i.m*(1/i.t) = j.f+k.f := by rw [rule.mi]; field_simp
  have hb : j.m*(1/j.t) = i.f+k.f := by rw [rule.mj]; field_simp
  have hc : k.m*(1/k.t) = i.f+j.f := by rw [rule.mk']; field_simp
  dsimp only
  rw [diag_eq e H i j k hi hH, diag_eq e H j k i hj hJ, diag_eq e H k i j hk hK]
  constructor
  · have hf : i.f*j.t*k.t*e = 4*H*i.f*(1/i.t) := by rw [hH]; field_simp
    unfold nom var
    rw [hp, hq, hr, hf, ← hH]
    exact nom_diagSq _ _ _ _ _ _ _ _ _ _ _ _ _ rule.cap ha hb hc
  · have hs : (i.s-e)^2 = spine e i j k + H*(1/j.t-1/k.t)^2 := by
      have hd : (i.s-e)^2 = i.s^2-e*i.t := by rw [rule.ti]; ring
      rw [hd, hp]
      unfold H
      field_simp
      ring
    rw [hs, hq, hr, det_diagSq _ _ _ _ _ _ _ _ _ _ rule.cap, ha, hb, hc]
    unfold vol area
    rw [← hH]
    ring

end Boost.Chord
