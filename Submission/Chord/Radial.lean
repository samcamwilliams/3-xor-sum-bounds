/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Rates

noncomputable section
namespace Boost.Chord

def gain (h : Rates) (x y z : ℝ) :=
  let u := x+y+z
  let d := (y+z)*(x+z)*(x+y)
  let a := u*(y+z)-y*z
  let b := u*(x+z)-x*z
  let c := u*(x+y)-x*y
  let i := 2*x*a
  let j := 2*y*b
  let k := 2*z*c
  let m := h.a*i+h.b*j+h.c*k
  let l := j*k*(h.u:ℝ)^2*h.b*h.c+k*i*(h.v:ℝ)^2*h.c*h.a+i*j*(h.w:ℝ)^2*h.a*h.b
  m^2*d^2*l

namespace RadialProof

set_option maxHeartbeats 2400000

private def layout (a b c i j k m d s t v w : ℝ) : Pattern :=
  ⟨w/d, ⟨s/d,i/d,a*i/m,(b+c-a)*d/(2*m)⟩,
    ⟨t/d,j/d,b*j/m,(c+a-b)*d/(2*m)⟩, ⟨v/d,k/d,c*k/m,(a+b-c)*d/(2*m)⟩⟩

private theorem identify (a b c i j k m d s t v w x y : ℝ)
    (hd : 0 < d) (hm : 0 < m) (mass : m = a*i+b*j+c*k)
    (hs : sides x y 1 = s/d) (ht : sides y 1 x = t/d) (hv : sides 1 x y = v/d)
    (total : w/d = s/d+t/d+v/d-2)
    (ei : i/d = 2*(s/d)-w/d) (ej : j/d = 2*(t/d)-w/d) (ek : k/d = 2*(v/d)-w/d) :
    measures a b c x y = layout a b c i j k m d s t v w := by
  have den : a*(i/d)+b*(j/d)+c*(k/d) = m/d := by rw [mass]; ring
  unfold measures layout
  dsimp only
  rw [hs, ht, hv, ← total, ← ei, ← ej, ← ek, den]
  congr 2 <;> field_simp <;> ring

private theorem estimate (a b c i j k m d s t v w r X Y Z l q g p u h : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hm : 0 < m) (hd : 0 < d) (hr : 0 < r)
    (hs : 4*r*s^2 = i*X) (ht : 4*r*t^2 = j*Y) (hv : 4*r*v^2 = k*Z)
    (hl : l = j*k*p^2*b*c+k*i*u^2*c*a+i*j*h^2*a*b)
    (hq : q = X*b*c+Y*c*a+Z*a*b-r*w*((a+b+c)^2-2*(a^2+b^2+c^2)))
    (prod : i*j*k = 4*w*r) (hw : 0 < w) (pos : 0 < l) (bound : ℝ)
    (cert : 0 ≤ w*(4*(a*b*c)*m*r*g^2-l*q) + m^2*d^2*l*bound) :
    let T := layout a b c i j k m d s t v w
    var T.e T.i T.j T.k - (g/d)^2/(p^2/T.i.m+u^2/T.j.m+h^2/T.k.m) ≤ bound := by
  let T := layout a b c i j k m d s t v w
  have energy : var T.e T.i T.j T.k = i*j*k*q/(4*r*m^2*d^2) := by
    have hr' : 0 < 4*r := by positivity
    dsimp only [T, layout, var]
    rw [div_pow, div_pow, div_pow, (eq_div_iff hr'.ne').mpr (show s^2*(4*r) = i*X by rw [mul_comm,hs]),
      (eq_div_iff hr'.ne').mpr (show t^2*(4*r) = j*Y by rw [mul_comm,ht]),
      (eq_div_iff hr'.ne').mpr (show v^2*(4*r) = k*Z by rw [mul_comm,hv]), hq]
    field_simp
    ring
  have dual : p^2/T.i.m+u^2/T.j.m+h^2/T.k.m = m*l/(a*b*c*i*j*k) := by
    dsimp only [T, layout]
    rw [hl]
    field_simp
  change var T.e T.i T.j T.k - (g/d)^2/(p^2/T.i.m+u^2/T.j.m+h^2/T.k.m) ≤ bound
  rw [energy, dual, show a*b*c*i*j*k = a*b*c*(i*j*k) by ring, prod]
  calc
    _ = -(w*(4*(a*b*c)*m*r*g^2-l*q))/(m^2*d^2*l) := by field_simp; ring
    _ ≤ bound := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [cert]

private theorem scaled (x y z d : ℝ) (hd : 0 < d) :
    sides (x/d) (y/d) (z/d) = sides x y z := by
  unfold sides
  rw [← add_div, ← add_div, div_mul_div_comm, div_mul_div_comm,
    div_div_div_cancel_right₀ (mul_pos hd hd).ne']

end RadialProof

open RadialProof

set_option maxHeartbeats 5000000 in
theorem radial {h : Rates} (sound : Sound h) {x y z g : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hcert : 0 ≤ 2*x*y*z*poly h 0 x y z + gain h x y z*g) :
    savedBy h.l h.m h.u h.v h.w h.K (measures h.a h.b h.c (x/z) (y/z)) ≤ g := by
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
  let s := u*x*(y+z)
  let t := u*y*(x+z)
  let v := u*z*(x+y)
  let w := 2*x*y*z
  let l := j*k*(h.u:ℝ)^2*h.b*h.c+k*i*(h.v:ℝ)^2*h.c*h.a+i*j*(h.w:ℝ)^2*h.a*h.b
  let q := 2*(b*c*u^2*x*(y+z)^2*h.b*h.c+c*a*u^2*y*(x+z)^2*h.c*h.a+
    a*b*u^2*z*(x+y)^2*h.a*h.b)-r*w*(((h.a:ℝ)+h.b+h.c)^2-
      2*((h.a:ℝ)^2+(h.b:ℝ)^2+(h.c:ℝ)^2))
  have hd : 0 < d := by unfold d; positivity
  have hs : sides (x/z) (y/z) 1 = s/d := by
    have sc := scaled x y z z hz
    rw [div_self hz.ne'] at sc
    rw [sc]; unfold sides s d u; field_simp; ring
  have ht : sides (y/z) 1 (x/z) = t/d := by
    have sc := scaled y z x z hz
    rw [div_self hz.ne'] at sc
    rw [sc]; unfold sides t d u; field_simp; ring
  have hv : sides 1 (x/z) (y/z) = v/d := by
    have sc := scaled z x y z hz
    rw [div_self hz.ne'] at sc
    rw [sc]; unfold sides v d u; field_simp; ring
  have ha : 0 < a := by
    unfold a u; nlinarith only [mul_pos hx (add_pos hy hz), sq_nonneg y, sq_nonneg z, mul_pos hy hz]
  have hb : 0 < b := by
    unfold b u; nlinarith only [mul_pos hy (add_pos hx hz), sq_nonneg x, sq_nonneg z, mul_pos hx hz]
  have hc : 0 < c := by
    unfold c u; nlinarith only [mul_pos hz (add_pos hx hy), sq_nonneg x, sq_nonneg y, mul_pos hx hy]
  have hi : 0 < i := by unfold i; positivity
  have hj : 0 < j := by unfold j; positivity
  have hk : 0 < k := by unfold k; positivity
  have pa : 0 < (h.a:ℝ) := by exact_mod_cast sound.a
  have pb : 0 < (h.b:ℝ) := by exact_mod_cast sound.b
  have pc : 0 < (h.c:ℝ) := by exact_mod_cast sound.c
  have hm : 0 < m := by unfold m; positivity
  have hr : 0 < r := by unfold r; positivity
  have total : w/d = s/d+t/d+v/d-2 := by
    field_simp
    unfold w s t v d u
    ring
  have ei : i/d = 2*(s/d)-w/d := by field_simp; unfold i a s w; ring
  have ej : j/d = 2*(t/d)-w/d := by field_simp; unfold j b t w; ring
  have ek : k/d = 2*(v/d)-w/d := by field_simp; unfold k c v w; ring
  have idT := identify h.a h.b h.c i j k m d s t v w (x/z) (y/z) hd hm rfl
    hs ht hv total ei ej ek
  have pu : 0 < (h.u:ℝ) := by exact_mod_cast sound.u
  have hl : 0 < l := by unfold l; positivity
  let G := (h.K+(0:ℝ))*d-h.l*u*y*(x+z)-h.m*u*z*(x+y)
  have H := estimate h.a h.b h.c i j k m d s t v w r (2*b*c*u^2*x*(y+z)^2)
    (2*c*a*u^2*y*(x+z)^2) (2*a*b*u^2*z*(x+y)^2) l q G h.u h.v h.w
    pa pb pc hi hj hk hm hd hr (by unfold r i s; ring) (by unfold r j t; ring)
    (by unfold r k v; ring) rfl (by unfold q; ring) (by unfold i j k w r; ring)
    (by unfold w; positivity) hl g hcert
  have shift : G/d = h.K-(h.l*(t/d)+h.m*(v/d)) := by
    field_simp
    unfold G t v
    ring
  rw [shift] at H
  rw [idT]
  exact H

end Boost.Chord
