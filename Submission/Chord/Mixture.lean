/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Terms

namespace Boost.Chord.Mirror

open Box
set_option maxHeartbeats 2000000

def mix (g a b c : Box) := g*(hull (hull 0 a) (hull b c))

private theorem mix_bound {g A B C : ℝ} {x : Triple} (h : Sane g x)
    {r : ℝ} (hr : 0 ≤ r) (ha : A ≤ r) (hb : B ≤ r) (hc : C ≤ r) :
    x.x*A+x.y*B+x.z*C ≤ g*r := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.h hr)
  rw [Triple.sum,add_mul,add_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha h.hx)
    (mul_le_mul_of_nonneg_left hb h.hy)) (mul_le_mul_of_nonneg_left hc h.hz)

private theorem mix_mem {g a b c : Box} {v A B C : ℝ} {x : Triple}
    (h : Sane v x) (hg : g.mem v) (ha : a.mem A) (hb : b.mem B) (hc : c.mem C) :
    (mix g a b c).mem (x.x*A+x.y*B+x.z*C) := by
  have hv : 0 ≤ v := le_trans (add_nonneg (add_nonneg h.hx h.hy) h.hz) h.h
  rcases hv.eq_or_lt with he | hv'
  · have he' := h.h
    unfold Triple.sum at he'
    rw [show x.x = 0 by linarith [h.hx,h.hy,h.hz],show x.y = 0 by linarith [h.hx,h.hy,h.hz],
      show x.z = 0 by linarith [h.hx,h.hy,h.hz]]
    simp only [zero_mul,zero_add]
    rw [← mul_zero v]
    refine hg.mul ?_
    intro ok
    change ((true && a.ok) && (b.ok && c.ok)) = true at ok
    simp only [hull,Int.cast_min,Int.cast_max,zero_mul]
    have ez := zero_mem rfl
    rw [zero_mul] at ez
    exact ⟨(min_le_of_left_le (min_le_of_left_le ez.1)),le_max_of_le_left (le_max_of_le_left ez.2)⟩
  have id := mul_div_cancel₀ (x.x*A+x.y*B+x.z*C) hv'.ne'
  rw [← id]
  refine hg.mul ?_
  let L := min (min 0 A) (min B C)
  let H := max (max 0 A) (max B C)
  have hL := zero_mem.minimum ha |>.minimum (hb.minimum hc)
  have hH := zero_mem.maximum ha |>.maximum (hb.maximum hc)
  have hh : x.x*A+x.y*B+x.z*C ≤ v*H := mix_bound h
    (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
  have hl : x.x*(-A)+x.y*(-B)+x.z*(-C) ≤ v*(-L) := mix_bound h
    (neg_nonneg.mpr (min_le_of_left_le (min_le_left _ _)))
    (neg_le_neg (min_le_of_left_le (min_le_right _ _)))
    (neg_le_neg (min_le_of_right_le (min_le_left _ _)))
    (neg_le_neg (min_le_of_right_le (min_le_right _ _)))
  intro ok
  have hvp : (0:ℝ) < scale := Int.cast_pos.mpr (by decide)
  exact ⟨(hL ok).1.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ hv').mpr (by linarith only [hl])) hvp.le),
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hv').mpr (by linarith only [hh])) hvp.le).trans (hH ok).2⟩

def unitMix (g : Box) (i j k : BLeg) :=
  mix g (1+1/(i.t*i.f)) (1-1/(i.t*j.f)) (1-1/(i.t*k.f))

private theorem unitMix_mem {g : Box} {v : ℝ} {i j k : BLeg} {I J K : Leg} {x : Triple}
    (h : Sane v x) (hg : g.mem v) (hi : i.mem I) (hj : j.mem J) (hk : k.mem K) :
    (unitMix g i j k).mem (change I J K x).x := by
  convert mix_mem h hg (one_mem.add (one_mem.div (hi.t.mul hi.f)))
    (one_mem.sub (one_mem.div (hi.t.mul hj.f))) (one_mem.sub (one_mem.div (hi.t.mul hk.f))) using 1 <;> try rfl
  dsimp only [change,wave,Triple.sum]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def b_change (g : Box) (i j k : BLeg) : BTriple :=
  ⟨unitMix g i j k,unitMix g j k i,unitMix g k i j⟩

theorem b_change_mem {g : Box} {v : ℝ} {i j k : BLeg} {I J K : Leg} {x : Triple}
    (h : Sane v x) (hg : g.mem v) (hi : i.mem I) (hj : j.mem J) (hk : k.mem K) :
    (b_change g i j k).mem (change I J K x) := by
  refine ⟨unitMix_mem h hg hi hj hk,?_,?_⟩
  · have hy : Sane v ⟨x.y,x.z,x.x⟩ := ⟨h.hy,h.hz,h.hx,by
      simpa only [Triple.sum,add_assoc,add_left_comm,add_comm] using h.h⟩
    convert unitMix_mem hy hg hj hk hi using 1 <;> try rfl
    dsimp only [change,wave,Triple.sum]; ring
  · have hz : Sane v ⟨x.z,x.x,x.y⟩ := ⟨h.hz,h.hx,h.hy,by
      simpa only [Triple.sum,add_assoc,add_left_comm,add_comm] using h.h⟩
    convert unitMix_mem hz hg hk hi hj using 1 <;> try rfl
    dsimp only [change,wave,Triple.sum]; ring

def payment (d : BTriple) (g : Box) (i j k : BLeg) :=
  let l := d.x+d.y+d.z
  let a := d.x/i.t
  let b := d.y/j.t
  let c := d.z/k.t
  mix g (l+(a-b-c)/i.f) (l+(b-c-a)/j.f) (l+(c-a-b)/k.f)

theorem payment_mem {g : Box} {v : ℝ} {i j k : BLeg} {I J K : Leg} {x : Triple}
    {d : BTriple} {D : Triple} (hd : d.mem D) (h : Sane v x)
    (hg : g.mem v) (hi : i.mem I) (hj : j.mem J) (hk : k.mem K) :
    (payment d g i j k).mem (D.dot (change I J K x)) := by
  have l := (hd.x.add hd.y).add hd.z
  have a := hd.x.div hi.t
  have b := hd.y.div hj.t
  have c := hd.z.div hk.t
  convert mix_mem h hg (l.add (((a.sub b).sub c).div hi.f))
    (l.add (((b.sub c).sub a).div hj.f)) (l.add (((c.sub a).sub b).div hk.f)) using 1 <;> try rfl
  dsimp only [change,wave,Triple.sum,Triple.dot]
  simp only [div_eq_mul_inv]
  ring

end Boost.Chord.Mirror
