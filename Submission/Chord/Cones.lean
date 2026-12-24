/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Cover
import Mathlib.Tactic.Convert

namespace Boost.Chord.Mirror

set_option maxHeartbeats 1000000

private theorem sector_apply {o : Ray} (ox : 0 < o.x) (oy : 0 < o.y) (oz : 0 < o.z)
    {f : Ray → Ray → Prop} (cover : sector f) (P : ℝ → ℝ → ℝ → Prop)
    (step : ∀ {a b : Ray}, f a b → ∀ s t u : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤ u →
      P (o.x*s+a.x*t+b.x*u) (o.y*s+a.y*t+b.y*u) (o.z*s+a.z*t+b.z*u))
    (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : P x y z := by
  obtain ⟨c1,c2,c3,c4,c5,c6⟩ := cover
  have px : 0 < (o.x : ℝ) := by exact_mod_cast ox
  have py : 0 < (o.y : ℝ) := by exact_mod_cast oy
  have pz : 0 < (o.z : ℝ) := by exact_mod_cast oz
  let s := min (x/o.x) (min (y/o.y) (z/o.z))
  have hs : 0 ≤ s := le_min (by positivity) (le_min (by positivity) (by positivity))
  have ax : s ≤ x/o.x := min_le_left _ _
  have ay : s ≤ y/o.y := (min_le_right _ _).trans (min_le_left _ _)
  have az : s ≤ z/o.z := (min_le_right _ _).trans (min_le_right _ _)
  have dx := (le_div_iff₀ px).mp ax
  have dy := (le_div_iff₀ py).mp ay
  have dz := (le_div_iff₀ pz).mp az
  have faces : s = x/o.x ∨ s = y/o.y ∨ s = z/o.z := by
    rcases min_choice (x/o.x) (min (y/o.y) (z/o.z)) with h | h
    · exact Or.inl h
    · exact Or.inr ((min_choice (y/o.y) (z/o.z)).imp (h.trans ·) (h.trans ·))
  rcases faces with h | h | h
  · have face := (eq_div_iff px.ne').mp h
    rcases le_total (2*(y-o.y*s)) (z-o.z*s) with hg | hg
    · convert step c3 s (z-o.z*s-2*(y-o.y*s)) (y-o.y*s) hs
        (by linarith only [hg]) (by linarith only [dy]) using 1 <;>
        norm_num <;> linarith only [face]
    · convert step c4 s ((z-o.z*s)/2) (y-o.y*s-(z-o.z*s)/2) hs
        (by linarith only [dz]) (by linarith only [hg]) using 1 <;>
        norm_num <;> linarith only [face]
  · have face := (eq_div_iff py.ne').mp h
    rcases le_total (z-o.z*s) (x-o.x*s) with hg | hg
    · convert step c1 s (x-o.x*s-(z-o.z*s)) (z-o.z*s) hs
        (by linarith only [hg]) (by linarith only [dz]) using 1 <;>
        norm_num <;> linarith only [face]
    · convert step c2 s (x-o.x*s) (z-o.z*s-(x-o.x*s)) hs
        (by linarith only [dx]) (by linarith only [hg]) using 1 <;> norm_num
      linarith only [face]
  · have face := (eq_div_iff pz.ne').mp h
    rcases le_total (x-o.x*s) (2*(y-o.y*s)) with hg | hg
    · convert step c5 s (y-o.y*s-(x-o.x*s)/2) ((x-o.x*s)/2) hs
        (by linarith only [hg]) (by linarith only [dx]) using 1 <;>
        norm_num <;> linarith only [face]
    · convert step c6 s (y-o.y*s) (x-o.x*s-2*(y-o.y*s)) hs
        (by linarith only [dy]) (by linarith only [hg]) using 1 <;> norm_num
      linarith only [face]

private theorem combine_le {l r x y z a b d : ℕ} {s t u : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (ha : l*x ≤ r*a) (hb : l*y ≤ r*b) (hd : l*z ≤ r*d) :
    l * (x*s+y*t+z*u) ≤ r * (a*s+b*t+d*u) := by
  have ha' : (l : ℝ)*x ≤ (r : ℝ)*a := by exact_mod_cast ha
  have hb' : (l : ℝ)*y ≤ (r : ℝ)*b := by exact_mod_cast hb
  have hd' : (l : ℝ)*z ≤ (r : ℝ)*d := by exact_mod_cast hd
  simp only [mul_add, ← mul_assoc]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha' hs)
    (mul_le_mul_of_nonneg_right hb' ht)) (mul_le_mul_of_nonneg_right hd' hu)

private def safe (h : Rates) (eps : ℕ) (c : Cell) (x y z : ℝ) :=
  0 < z → c.holds (x/z) (y/z) ∨ 0 ≤ poly h eps x y z

private theorem inner_safe {h : Rates} {eps : ℕ} {c : Cell} {o a b : Ray}
    (ho : enclosed c o) (ha : enclosed c a) (hb : enclosed c b)
    (s t u : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    safe h eps c (o.x*s+a.x*t+b.x*u) (o.y*s+a.y*t+b.y*u) (o.z*s+a.z*t+b.z*u) := by
  intro hz
  left
  unfold Cell.holds coord
  have pos : (0 : ℝ) < 100000000 := by norm_num
  rw [div_le_div_iff₀ pos hz, div_le_div_iff₀ hz pos, div_le_div_iff₀ pos hz,
    div_le_div_iff₀ hz pos, mul_comm _ (100000000 : ℝ), mul_comm _ (100000000 : ℝ)]
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Nat.cast_ofNat] using combine_le hs ht hu ho.1 ha.1 hb.1
  · simpa only [Nat.cast_ofNat] using combine_le hs ht hu ho.2.1 ha.2.1 hb.2.1
  · simpa only [Nat.cast_ofNat] using combine_le hs ht hu ho.2.2.1 ha.2.2.1 hb.2.2.1
  · simpa only [Nat.cast_ofNat] using combine_le hs ht hu ho.2.2.2 ha.2.2.2 hb.2.2.2

private theorem band_safe {h : Rates} {eps : ℕ} {c : Cell} {o a b : Ray}
    (ok : BandOK h eps c o a b) (s t u : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    safe h eps c (o.x*s+a.x*t+b.x*u) (o.y*s+a.y*t+b.y*u) (o.z*s+a.z*t+b.z*u) := by
  obtain ⟨r,q,hr,hq,ho,ha,hb,mid,far⟩ := ok
  have pr : 0 < (r : ℝ) := by exact_mod_cast hr
  have pq : 0 < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨v,hv,rfl⟩ : ∃ v : ℝ, 0 ≤ v ∧ t = (r : ℝ)*v :=
    ⟨t/r, div_nonneg ht pr.le, (mul_div_cancel₀ t pr.ne').symm⟩
  obtain ⟨w,hw,rfl⟩ : ∃ w : ℝ, 0 ≤ w ∧ u = (q : ℝ)*w :=
    ⟨u/q, div_nonneg hu pq.le, (mul_div_cancel₀ u pq.ne').symm⟩
  rcases le_total (v+w) s with inside | outside
  · convert inner_safe (h := h) (eps := eps) ho ha hb (s-(v+w)) v w (sub_nonneg.mpr inside) hv hw
      using 1 <;> simp only [shift, Nat.cast_add, Nat.cast_mul] <;> ring
  intro _
  right
  rcases le_total w s with near | beyond
  · convert mid (s-w) w (r*(v+w-s)) (sub_nonneg.mpr near) hw
      (mul_nonneg pr.le (sub_nonneg.mpr outside)) using 2 <;>
      simp only [shift, Nat.cast_add, Nat.cast_mul] <;> ring
  · convert far s (r*v) (q*(w-s)) hs ht (mul_nonneg pq.le (sub_nonneg.mpr beyond)) using 2 <;>
      simp only [shift, Nat.cast_add, Nat.cast_mul] <;> ring

theorem cones : Cones := by
  intro h eps o ox oy oz
  constructor
  · intro cover
    exact sector_apply ox oy oz cover (fun x y z => 0 ≤ poly h eps x y z) (fun ok => ok)
  · intro c cover x y z hx hy hz
    exact sector_apply ox oy oz cover (safe h eps c) band_safe x y z hx hy hz hz

end Boost.Chord.Mirror
