/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Boost.Curve

private theorem contact {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (h : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      4 * (y*z*s + z*x*t + x*y*u) ≤ (x+y+z)^2) :
    ∃ r x y z : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z = 1 ∧
      4 * (y*z*(1-r*(1-s)) + z*x*(1-r*(1-t)) + x*y*(1-r*(1-u))) = 1 ∧
      ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c = 1 →
        4 * (b*c*(1-r*(1-s)) + c*a*(1-r*(1-t)) + a*b*(1-r*(1-u))) ≤ 1 := by
  let f (r x y z : ℝ) :=
    4 * (y*z*(1-r*(1-s)) + z*x*(1-r*(1-t)) + x*y*(1-r*(1-u)))
  let box : Set (ℝ × ℝ × ℝ × ℝ) := Set.Icc (1/4,0,0,0) (1,1,1,1)
  let domain := box ∩ {p | p.2.1 + p.2.2.1 + p.2.2.2 = 1} ∩
    {p | 1 ≤ f p.1 p.2.1 p.2.2.1 p.2.2.2}
  have hc : IsCompact domain := by
    apply IsCompact.inter_right (IsCompact.inter_right isCompact_Icc _)
    · exact isClosed_le continuous_const (by unfold f; fun_prop)
    · exact isClosed_eq (by fun_prop) continuous_const
  have hn : domain.Nonempty := by
    refine ⟨(1/4,1/3,1/3,1/3), ⟨?_, ?_⟩, ?_⟩
    · change ((1:ℝ)/4 ≤ 1/4 ∧ 0 ≤ (1:ℝ)/3 ∧ 0 ≤ (1:ℝ)/3 ∧ 0 ≤ (1:ℝ)/3) ∧
        (1:ℝ)/4 ≤ 1 ∧ (1:ℝ)/3 ≤ 1 ∧ (1:ℝ)/3 ≤ 1 ∧ (1:ℝ)/3 ≤ 1
      norm_num
    · norm_num
    · change 1 ≤ f (1/4) (1/3) (1/3) (1/3)
      unfold f
      linarith
  obtain ⟨⟨r,x,y,z⟩, ⟨⟨hbox, hsum⟩, hval⟩, hmax⟩ :=
    hc.exists_isMaxOn hn continuous_fst.continuousOn
  change x+y+z = 1 at hsum
  change 1 ≤ f r x y z at hval
  change (1/4 ≤ r ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ∧ r ≤ 1 ∧ x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 at hbox
  obtain ⟨⟨hr,hx,hy,hz⟩, hr', _⟩ := hbox
  have bound (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc' : 0 ≤ c) (habc : a+b+c = 1) :
      f r a b c ≤ 1 := by
    have hend : f 1 a b c ≤ 1 := by
      simpa [f, habc] using h a b c ha hb hc'
    by_contra! hbad
    have hcont : Continuous (fun q => f q a b c) := by unfold f; fun_prop
    obtain ⟨q, ⟨hlo,hhi⟩, he⟩ :=
      intermediate_value_Icc' hr' hcont.continuousOn (show (1:ℝ) ∈ Set.Icc _ _ from ⟨hend,hbad.le⟩)
    have hmem : (q,a,b,c) ∈ domain := by
      refine ⟨⟨?_, habc⟩, he.ge⟩
      exact ⟨⟨hr.trans hlo, ha, hb, hc'⟩, hhi, by linarith, by linarith, by linarith⟩
    have hqr : q ≤ r := hmax hmem
    exact hbad.ne (by rw [← le_antisymm hqr hlo]; exact he.symm)
  exact ⟨r,x,y,z, by linarith, hr', hx, hy, hz, hsum,
    le_antisymm (bound x y z hx hy hz hsum) hval, bound⟩

private theorem homogeneous_bound {s t u : ℝ}
    (h : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c = 1 →
      4 * (b*c*s + c*a*t + a*b*u) ≤ 1)
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    4 * (y*z*s + z*x*t + x*y*u) ≤ (x+y+z)^2 := by
  rcases (add_nonneg (add_nonneg hx hy) hz).eq_or_lt with he | hp
  · have hx' : x = 0 := by linarith
    have hy' : y = 0 := by linarith
    simp [hx', hy', sq_nonneg]
  have hn := h (x/(x+y+z)) (y/(x+y+z)) (z/(x+y+z)) (by positivity) (by positivity)
    (by positivity) (by rw [← add_div, ← add_div, div_self hp.ne'])
  field_simp at hn
  linarith only [hn]

private theorem contact_coordinate {s t u x y z : ℝ} (hs : s < 1) (ht : t < 1) (hu : u < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x+y+z = 1)
    (he : 4 * (y*z*s + z*x*t + x*y*u) = 1)
    (h : ∀ w : ℝ, 0 ≤ w → 4 * (y*z*s + z*w*t + w*y*u) ≤ (w+y+z)^2) :
    0 < 1-2*x ∧ 1-2*x = 4*y*z*s := by
  have hxp : 0 < x := by
    rcases hx.eq_or_lt with hx' | hx'
    · rw [← hx'] at hsum he
      have hyz : 0 < y*z := by
        rcases (mul_nonneg hy hz).eq_or_lt with hzero | hpos
        · rw [← hzero] at he
          norm_num at he
        exact hpos
      have hone : (y+z)^2 = 1 := by rw [show y+z = 1 by linarith]; norm_num
      linarith only [he, hone, sq_nonneg (y-z), mul_lt_mul_of_pos_left hs hyz]
    exact hx'
  have he' : 4 * (y*z*s + z*x*t + x*y*u) = (x+y+z)^2 := by rw [he, hsum]; norm_num
  let d := 2*(z*t+y*u)-y-z
  have hd : 0 ≤ d := by
    by_contra! hneg
    have hxd := mul_neg_of_pos_of_neg hxp hneg
    unfold d at hxd
    linarith only [hxd, h 0 le_rfl, he', sq_nonneg x]
  have hdmin : (x-d)^2 ≤ 0 := by
    have hv := h d hd
    unfold d at hv ⊢
    linarith only [hv, he']
  have hxd := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdmin (sq_nonneg _)))
  unfold d at hxd
  have hlin : 2*(z*t+y*u) = 1 := by linarith only [hxd, hsum]
  constructor
  · rcases hy.eq_or_lt with hy' | hy'
    · rcases hz.eq_or_lt with hz' | hz'
      · rw [← hy', ← hz'] at hlin
        norm_num at hlin
      rw [← hy'] at hlin hsum
      linarith only [hlin, hsum, mul_lt_mul_of_pos_left ht hz']
    linarith only [hlin, hsum, mul_lt_mul_of_pos_left hu hy', mul_le_mul_of_nonneg_left ht.le hz]
  · linarith only [he, congrArg (fun v => x*v) hlin]

theorem boundary {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (h₀ : s < 1) (h₁ : t < 1) (h₂ : u < 1)
    (h : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      4 * (y*z*s + z*x*t + x*y*u) ≤ (x+y+z)^2) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c = 1 ∧
      s ≤ a/((a+b)*(a+c)) ∧ t ≤ b/((a+b)*(b+c)) ∧ u ≤ c/((a+c)*(b+c)) := by
  obtain ⟨r,x,y,z,hr,hr',hx,hy,hz,hsum,he,hb⟩ := contact hs ht hu h
  have sides (v : ℝ) (hv : v < 1) : v ≤ 1-r*(1-v) ∧ 1-r*(1-v) < 1 := by
    constructor
    · linarith only [mul_le_mul_of_nonneg_right hr' (sub_nonneg.mpr hv.le)]
    · exact sub_lt_self _ (mul_pos hr (sub_pos.mpr hv))
  obtain ⟨hs',hs₁⟩ := sides s h₀
  obtain ⟨ht',ht₁⟩ := sides t h₁
  obtain ⟨hu',hu₁⟩ := sides u h₂
  have bound := homogeneous_bound hb
  obtain ⟨ha,ea⟩ := contact_coordinate hs₁ ht₁ hu₁ hx hy hz hsum he
    (fun w hw => bound w y z hw hy hz)
  obtain ⟨hb',eb⟩ := contact_coordinate ht₁ hu₁ hs₁ hy hz hx
    (by linarith only [hsum]) (by linarith only [he])
    (fun w hw => by linarith only [bound x w z hx hw hz])
  obtain ⟨hc,ec⟩ := contact_coordinate hu₁ hs₁ ht₁ hz hx hy
    (by linarith only [hsum]) (by linarith only [he])
    (fun w hw => by linarith only [bound x y w hx hy hw])
  refine ⟨1-2*x,1-2*y,1-2*z,ha,hb',hc,by linarith only [hsum], ?_, ?_, ?_⟩
  · refine hs'.trans ((le_div_iff₀ (mul_pos (add_pos ha hb') (add_pos ha hc))).mpr ?_)
    rw [show 1-2*x+(1-2*y) = 2*z by linarith only [hsum],
      show 1-2*x+(1-2*z) = 2*y by linarith only [hsum], ea]
    exact le_of_eq (by ring)
  · refine ht'.trans ((le_div_iff₀ (mul_pos (add_pos ha hb') (add_pos hb' hc))).mpr ?_)
    rw [show 1-2*x+(1-2*y) = 2*z by linarith only [hsum],
      show 1-2*y+(1-2*z) = 2*x by linarith only [hsum], eb]
    exact le_of_eq (by ring)
  · refine hu'.trans ((le_div_iff₀ (mul_pos (add_pos ha hc) (add_pos hb' hc))).mpr ?_)
    rw [show 1-2*x+(1-2*z) = 2*y by linarith only [hsum],
      show 1-2*y+(1-2*z) = 2*x by linarith only [hsum], ec]
    exact le_of_eq (by ring)

end Boost.Curve
