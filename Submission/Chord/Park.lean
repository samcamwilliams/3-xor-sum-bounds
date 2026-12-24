/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
/- Extended with park_three_quads, abs_sub_units_le_of_bounds, and fit_shift_le for OPT_12 BL2x2. -/
import Submission.Chord.Guardrail

namespace Boost.Chord.Mirror

namespace ParkProof

private theorem scale_pos : 0 < (scale : ℝ) := Int.cast_pos.mpr (by decide)

private def triangle (P : ℝ → ℝ → Prop) (a b c d : ℤ) :=
  ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → t + u ≤ 1 → P (a*t + c*u) (b*t + d*u)

private theorem flip {P : ℝ → ℝ → Prop} {a b c d : ℤ} (r : triangle P a b c d) :
    triangle P c d a b := by
  intro t u ht hu htu
  rw [add_comm ((c : ℝ)*t), add_comm ((d : ℝ)*t)]
  exact r u t hu ht (by rwa [add_comm])

private theorem quadrant {P : ℝ → ℝ → Prop} {a b : ℤ}
    (r : triangle P a 0 a b) (s : triangle P 0 b a b)
    {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    P (a*p) (b*q) := by
  rcases le_total q p with h | h
  · have hr := r (p-q) q (sub_nonneg.mpr h) hq (by rwa [sub_add_cancel])
    simpa only [Int.cast_zero, zero_mul, zero_add, ← mul_add, sub_add_cancel] using hr
  · have hs := s (q-p) p (sub_nonneg.mpr h) hp (by rwa [sub_add_cancel])
    simpa only [Int.cast_zero, zero_mul, zero_add, ← mul_add, sub_add_cancel] using hs

private theorem normalize {a : ℤ} (ha : 0 < a) {x : ℝ} (hx : |x| ≤ signedUnits a) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ (x*scale = a*p ∨ x*scale = (-a : ℤ)*p) := by
  have ha' : 0 < (a : ℝ) := Int.cast_pos.mpr ha
  have h : |x*scale| ≤ (a : ℝ) := by
    rw [abs_mul, abs_of_pos scale_pos]
    exact (le_div_iff₀ scale_pos).mp hx
  refine ⟨|x*scale| / (a : ℝ), div_nonneg (abs_nonneg _) ha'.le,
    (div_le_one ha').mpr h, ?_⟩
  rw [Int.cast_neg, neg_mul, mul_div_cancel₀ _ ha'.ne']
  rcases le_total 0 (x*scale) with hp | hn
  · exact Or.inl (abs_of_nonneg hp).symm
  · right; rw [abs_of_nonpos hn, neg_neg]

private theorem normalize_nonneg {a : ℤ} (ha : 0 < a) {x : ℝ} (hx0 : 0 ≤ x) (hx : |x| ≤ signedUnits a) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ x*scale = a*p := by
  have ha' : 0 < (a : ℝ) := Int.cast_pos.mpr ha
  have hxs : 0 ≤ x*scale := mul_nonneg hx0 scale_pos.le
  have h : x*scale ≤ (a : ℝ) := by
    rw [abs_of_nonneg hx0] at hx
    exact (le_div_iff₀ scale_pos).mp hx
  exact ⟨x*scale / (a : ℝ), div_nonneg hxs ha'.le, (div_le_one ha').mpr h,
    (mul_div_cancel₀ _ ha'.ne').symm⟩

private def cert (h : Rates) (o : Origin) (v : FitData) (A B : ℝ) : Prop :=
  let x := (o.a : ℝ) + A
  let y := (o.b : ℝ) + B
  let z := (scale : ℝ)
  0 ≤ 2*x*y*z*poly h 0 x y z * (scale*z^2) + gain h x y z * v.form A B z

private theorem restrict {h : Rates} {o : Origin} {v : FitData} {a b c d : ℤ}
    (r : road h o v a b c d) : triangle (cert h o v) a b c d := by
  intro t u ht hu htu
  have hr := r (1-(t+u)) t u (sub_nonneg.mpr htu) ht hu
  simpa only [cert, show 1-(t+u)+t+u = 1 by ring, mul_one] using hr

private theorem form_eq (v : FitData) (x y : ℝ) :
    v.form (x*scale) (y*scale) scale = v.actual x y * (scale*(scale : ℝ)^2) := by
  have hz := scale_pos
  dsimp only [FitData.form, FitData.actual, signedUnits]
  field_simp

private theorem translate (a : ℕ) (x : ℝ) : (a : ℝ) + (x-units a)*scale = x*scale := by
  simp only [units, BoxValue, numbered, Int.cast_natCast, sub_mul,
    div_mul_cancel₀ _ scale_pos.ne', add_sub_cancel]

private theorem finish {h : Rates} {o : Origin} {v : FitData} (sound : Sound h)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc : cert h o v ((x-units o.a)*scale) ((y-units o.b)*scale)) :
    savedBy h.l h.m h.u h.v h.w h.K (measures h.a h.b h.c x y) ≤
      v.actual (x-units o.a) (y-units o.b) := by
  have hz := scale_pos
  dsimp only [cert] at hc
  rw [translate, translate, form_eq, ← mul_assoc (gain _ _ _ _), ← add_mul] at hc
  have hpos : 0 < (scale : ℝ)*(scale : ℝ)^2 := by positivity
  have hr := radial sound (mul_pos hx hz) (mul_pos hy hz) hz
    (nonneg_of_mul_nonneg_left hc hpos)
  simpa only [mul_div_cancel_right₀ _ hz.ne'] using hr

end ParkProof

open ParkProof in
theorem park {h : Rates} {o : Origin} {v : FitData} {a b : ℤ}
    (sound : Sound h) (ha : 0 < a) (hb : 0 < b)
    (r0 : road h o v a 0 a b) (r1 : road h o v a b 0 b)
    (r2 : road h o v 0 b (-a) b) (r3 : road h o v (-a) b (-a) 0)
    (r4 : road h o v (-a) 0 (-a) (-b)) (r5 : road h o v (-a) (-b) 0 (-b))
    (r6 : road h o v 0 (-b) a (-b)) (r7 : road h o v a (-b) a 0) :
    ∀ x y : ℝ, 0 < x → 0 < y → |x-units o.a| ≤ signedUnits a →
      |y-units o.b| ≤ signedUnits b →
      savedBy h.l h.m h.u h.v h.w h.K (measures h.a h.b h.c x y) ≤
        v.actual (x-units o.a) (y-units o.b) := by
  intro x y hx hy hX hY
  apply finish sound hx hy
  obtain ⟨p,hp,hp',ep⟩ := normalize ha hX
  obtain ⟨q,hq,hq',eq⟩ := normalize hb hY
  rcases ep with ep | ep <;> rcases eq with eq | eq <;> rw [ep,eq]
  · exact quadrant (restrict r0) (flip (restrict r1)) hp hp' hq hq'
  · exact quadrant (flip (restrict r7)) (restrict r6) hp hp' hq hq'
  · exact quadrant (flip (restrict r3)) (restrict r2) hp hp' hq hq'
  · exact quadrant (restrict r4) (flip (restrict r5)) hp hp' hq hq'

open ParkProof in
theorem park_three_quads {h : Rates} {o : Origin} {v : FitData} {a b : ℤ}
    (sound : Sound h) (ha : 0 < a) (hb : 0 < b)
    (r0 : road h o v a 0 a b) (r1 : road h o v a b 0 b)
    (r2 : road h o v 0 b (-a) b) (r3 : road h o v (-a) b (-a) 0)
    (r6 : road h o v 0 (-b) a (-b)) (r7 : road h o v a (-b) a 0) :
    ∀ x y : ℝ, 0 < x → 0 < y → (units o.a ≤ x ∨ units o.b ≤ y) →
      |x-units o.a| ≤ signedUnits a → |y-units o.b| ≤ signedUnits b →
      savedBy h.l h.m h.u h.v h.w h.K (measures h.a h.b h.c x y) ≤
        v.actual (x-units o.a) (y-units o.b) := by
  intro x y hx hy h3 hX hY
  apply finish sound hx hy
  rcases h3 with hxa | hyb
  · obtain ⟨p,hp,hp',ep⟩ := normalize_nonneg ha (sub_nonneg.mpr hxa) hX
    obtain ⟨q,hq,hq',eq⟩ := normalize hb hY
    rcases eq with eq | eq <;> rw [ep,eq]
    · exact quadrant (restrict r0) (flip (restrict r1)) hp hp' hq hq'
    · exact quadrant (flip (restrict r7)) (restrict r6) hp hp' hq hq'
  · obtain ⟨p,hp,hp',ep⟩ := normalize ha hX
    obtain ⟨q,hq,hq',eq⟩ := normalize_nonneg hb (sub_nonneg.mpr hyb) hY
    rcases ep with ep | ep <;> rw [ep,eq]
    · exact quadrant (restrict r0) (flip (restrict r1)) hp hp' hq hq'
    · exact quadrant (flip (restrict r3)) (restrict r2) hp hp' hq hq'

theorem abs_sub_units_le_of_bounds {lo hi c h : ℕ} {X : ℝ}
    (hlo : units lo ≤ X) (hhi : X ≤ units hi)
    (h1 : (c : ℤ) - (lo : ℤ) ≤ (h : ℤ)) (h2 : (hi : ℤ) - (c : ℤ) ≤ (h : ℤ)) :
    |X - units c| ≤ signedUnits h := by
  have hs : 0 < (scale : ℝ) := ParkProof.scale_pos
  rw [abs_le]
  constructor
  · have h1r : ((c : ℝ) - (lo : ℝ)) ≤ (h : ℝ) := by exact_mod_cast h1
    have hdiv : ((lo : ℝ) - (c : ℝ)) / (scale : ℝ) ≥ -((h : ℝ) / (scale : ℝ)) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hs.le
    simp only [units, BoxValue, numbered, signedUnits, Int.cast_natCast] at hlo ⊢
    rw [sub_div] at hdiv
    linarith
  · have h2r : ((hi : ℝ) - (c : ℝ)) ≤ (h : ℝ) := by exact_mod_cast h2
    have hdiv : ((hi : ℝ) - (c : ℝ)) / (scale : ℝ) ≤ (h : ℝ) / (scale : ℝ) :=
      div_le_div_of_nonneg_right h2r hs.le
    simp only [units, BoxValue, numbered, signedUnits, Int.cast_natCast] at hhi ⊢
    rw [sub_div] at hdiv
    linarith

theorem signedUnits_le_one {a : ℤ} (ha : a ≤ scale) : signedUnits a ≤ 1 :=
  (div_le_one ParkProof.scale_pos).mpr (Int.cast_le.mpr ha)

theorem fit_shift_le {o o' : Origin} {v v' : FitData} {x y : ℝ}
    (hxx : v'.XX = v.XX) (hxy : v'.XY = v.XY) (hyy : v'.YY = v.YY)
    (hx : |x - units o'.a| ≤ 1) (hy : |y - units o'.b| ≤ 1)
    (hcert :
      let da : ℤ := (o'.a : ℤ) - (o.a : ℤ)
      let db : ℤ := (o'.b : ℤ) - (o.b : ℤ)
      let S : ℤ := scale
      let I0 : ℤ := S^2 * (v.base - v'.base) + S * (da * v.X + db * v.Y) + (da^2 * v.XX + da * db * v.XY + db^2 * v.YY)
      let I1 : ℤ := S * (v.X - v'.X) + (2 * da * v.XX + db * v.XY)
      let I2 : ℤ := S * (v.Y - v'.Y) + (da * v.XY + 2 * db * v.YY)
      S * |I1| + S * |I2| ≤ I0) :
    v'.actual (x - units o'.a) (y - units o'.b) ≤ v.actual (x - units o.a) (y - units o.b) := by
  have hs : 0 < (scale : ℝ) := ParkProof.scale_pos
  have hs' : (scale : ℝ) ≠ 0 := ParkProof.scale_pos.ne'
  set u : ℝ := x - units o'.a
  set w : ℝ := y - units o'.b
  set da : ℤ := (o'.a : ℤ) - (o.a : ℤ)
  set db : ℤ := (o'.b : ℤ) - (o.b : ℤ)
  set S : ℤ := scale
  set I0 : ℤ := S^2 * (v.base - v'.base) + S * (da * v.X + db * v.Y) + (da^2 * v.XX + da * db * v.XY + db^2 * v.YY)
  set I1 : ℤ := S * (v.X - v'.X) + (2 * da * v.XX + db * v.XY)
  set I2 : ℤ := S * (v.Y - v'.Y) + (da * v.XY + 2 * db * v.YY)
  have hdx : x - units o.a = u + (da : ℝ) / (S : ℝ) := by
    simp only [u, da, S, units, BoxValue, numbered, Int.cast_sub, Int.cast_natCast]
    field_simp; ring
  have hdy : y - units o.b = w + (db : ℝ) / (S : ℝ) := by
    simp only [w, db, S, units, BoxValue, numbered, Int.cast_sub, Int.cast_natCast]
    field_simp; ring
  have hid : (S : ℝ)^3 * (v.actual (x - units o.a) (y - units o.b) - v'.actual u w) =
      (I0 : ℝ) + (S : ℝ) * (I1 : ℝ) * u + (S : ℝ) * (I2 : ℝ) * w := by
    rw [hdx, hdy]
    simp only [FitData.actual, signedUnits, hxx, hxy, hyy, I0, I1, I2, S]
    push_cast
    have hsc : (scale : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
    field_simp [hsc]; ring
  have hb1 : -((S : ℝ) * |(I1 : ℝ)|) ≤ (S : ℝ) * (I1 : ℝ) * u := by
    have ha : |(S : ℝ) * (I1 : ℝ) * u| ≤ (S : ℝ) * |(I1 : ℝ)| := by
      rw [abs_mul, abs_mul, abs_of_pos hs]
      exact mul_le_of_le_one_right (by positivity) hx
    exact (abs_le.mp ha).1
  have hb2 : -((S : ℝ) * |(I2 : ℝ)|) ≤ (S : ℝ) * (I2 : ℝ) * w := by
    have ha : |(S : ℝ) * (I2 : ℝ) * w| ≤ (S : ℝ) * |(I2 : ℝ)| := by
      rw [abs_mul, abs_mul, abs_of_pos hs]
      exact mul_le_of_le_one_right (by positivity) hy
    exact (abs_le.mp ha).1
  have hc' : (S : ℝ) * |(I1 : ℝ)| + (S : ℝ) * |(I2 : ℝ)| ≤ (I0 : ℝ) := by exact_mod_cast hcert
  have hdiff : 0 ≤ (S : ℝ)^3 * (v.actual (x - units o.a) (y - units o.b) - v'.actual u w) := by
    linarith only [hid, hb1, hb2, hc']
  have hnn : 0 ≤ v.actual (x - units o.a) (y - units o.b) - v'.actual u w :=
    nonneg_of_mul_nonneg_right hdiff (by positivity)
  linarith

end Boost.Chord.Mirror
