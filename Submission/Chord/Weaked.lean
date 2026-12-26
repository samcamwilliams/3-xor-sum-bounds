/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
/- Weak coefficient certificates for road polynomials.
Allows the single coefficient of `u` (t-degree 0) to be negative when the
quadratic coefficient dominates by discriminant: c1^2 <= 4 c0 c2. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Expand

namespace Boost.Chord.Mirror.Expand

open Ex

/-- `true` when `c1` is nonnegative or, if `c1` is negative, when the
quadratic `c0 + c1*u + c2*u^2` is nonnegative by the discriminant test. -/
def nnOrDisc (c0 c1 c2 : Int) : Bool :=
  nn c0 && nn c2 && (nn c1 || decide (c1 * c1 ≤ 4 * c0 * c2))

/-- Like `ok`, but tolerates a negative coefficient of `u` in the `t^0` row
when the `t^0` slice is nonnegative by the quadratic discriminant test. -/
def okWeak (p : P3) : Bool :=
  match p with
  | [] => false
  | row :: [] =>
      match row with
      | [] => true
      | urow :: trest =>
          trest.all (fun r => r.all nn) &&
            (match urow with
             | [] => true
             | c0 :: [] => nn c0
             | c0 :: c1 :: [] => nn c0 && nn c1
             | c0 :: c1 :: c2 :: urest => nnOrDisc c0 c1 c2 && urest.all nn)
  | _ => false

theorem neg_of_nn_false : ∀ k : Int, nn k = false → k < 0
  | .ofNat _, h => by simp [nn] at h
  | .negSucc _, _ => by simp

private theorem p1_nonneg {r : P1} (h : r.all nn = true) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ e1 u r := by
  exact leval_nonneg (e := fun k : Int => (k : ℝ)) hu r (fun a ha => by
    have hk := (List.all_eq_true.mp h) a ha
    exact nn_sound a hk)

private theorem p1_weak_nonneg {c0 c1 c2 : Int} {urest : P1}
    (h0 : nn c0 = true) (h2 : nn c2 = true)
    (h12 : (nn c1 || decide (c1 * c1 ≤ 4 * c0 * c2)) = true)
    (hrest : urest.all nn = true) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ e1 u (c0 :: c1 :: c2 :: urest) := by
  have hc0 : (0 : ℝ) ≤ (c0 : ℝ) := nn_sound c0 h0
  have hc2 : (0 : ℝ) ≤ (c2 : ℝ) := nn_sound c2 h2
  have hrestR : (0 : ℝ) ≤ e1 u urest := p1_nonneg hrest hu
  have heq : e1 u (c0 :: c1 :: c2 :: urest) =
      ((c0 : ℝ) + (c1 : ℝ) * u + (c2 : ℝ) * u ^ 2) + u ^ 3 * e1 u urest := by
    change (c0 : ℝ) + u * ((c1 : ℝ) + u * ((c2 : ℝ) + u * e1 u urest)) = _
    ring
  rw [heq]
  have hcube : 0 ≤ u ^ 3 * e1 u urest := mul_nonneg (pow_nonneg hu 3) hrestR
  have hquad : 0 ≤ (c0 : ℝ) + (c1 : ℝ) * u + (c2 : ℝ) * u ^ 2 := by
    by_cases hc1 : nn c1 = true
    · have hc1R : (0 : ℝ) ≤ (c1 : ℝ) := nn_sound c1 hc1
      have hc1u : 0 ≤ (c1 : ℝ) * u := mul_nonneg hc1R hu
      have hc2u2 : 0 ≤ (c2 : ℝ) * u ^ 2 := mul_nonneg hc2 (sq_nonneg u)
      linarith
    · have hdisc : decide (c1 * c1 ≤ 4 * c0 * c2) = true := by
        rcases Bool.or_eq_true_iff.mp h12 with h | h
        · exact absurd h hc1
        · exact h
      have hc1false : nn c1 = false := by
        cases h : nn c1 with
        | false => rfl
        | true => exact absurd h hc1
      have hc1neg : (c1 : ℝ) < 0 := by
        have hlt : c1 < 0 := neg_of_nn_false c1 hc1false
        exact_mod_cast hlt
      have hc1ne : (c1 : ℝ) ≠ 0 := ne_of_lt hc1neg
      have hsqq : 0 < (c1 : ℝ) ^ 2 := by positivity
      have hleR : (c1 : ℝ) * (c1 : ℝ) ≤ 4 * (c0 : ℝ) * (c2 : ℝ) := by
        have hle : c1 * c1 ≤ 4 * c0 * c2 := of_decide_eq_true hdisc
        exact_mod_cast hle
      have hc2pos : 0 < (c2 : ℝ) := by
        by_contra hle
        push_neg at hle
        have hprod : 4 * (c0 : ℝ) * (c2 : ℝ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
        linarith
      have hpos : 0 < 4 * (c2 : ℝ) := by linarith
      have hmul : 0 ≤ (4 * (c2 : ℝ)) * ((c0 : ℝ) + (c1 : ℝ) * u + (c2 : ℝ) * u ^ 2) := by
        have hid : (4 * (c2 : ℝ)) * ((c0 : ℝ) + (c1 : ℝ) * u + (c2 : ℝ) * u ^ 2) =
            (2 * (c2 : ℝ) * u + (c1 : ℝ)) ^ 2 + (4 * (c0 : ℝ) * (c2 : ℝ) - (c1 : ℝ) ^ 2) := by
          ring
        rw [hid]
        exact add_nonneg (sq_nonneg _) (by linarith)
      exact nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hmul) hpos
  exact add_nonneg hquad hcube

private theorem p2_weak_nonneg {row : P2} (h : okWeak [row] = true) {t u : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) : 0 ≤ e2 t u row := by
  match row, h with
  | [], _ => simp [e2, leval]
  | urow :: trest, h =>
      simp only [okWeak, Bool.and_eq_true_iff, List.all_eq_true] at h
      obtain ⟨htre, hurow⟩ := h
      have h1 : 0 ≤ e1 u urow := by
        match urow, hurow with
        | [], _ => simp [e1, leval]
        | c0 :: [], h0 => simpa [e1, leval] using nn_sound c0 h0
        | c0 :: c1 :: [], h01 =>
            simp only [Bool.and_eq_true_iff] at h01
            have hc0 : (0 : ℝ) ≤ (c0 : ℝ) := nn_sound c0 h01.1
            have hc1 : (0 : ℝ) ≤ (c1 : ℝ) := nn_sound c1 h01.2
            have heq : e1 u (c0 :: c1 :: []) = (c0 : ℝ) + u * (c1 : ℝ) := by
              change (c0 : ℝ) + u * ((c1 : ℝ) + u * 0) = _
              ring
            rw [heq]
            exact add_nonneg hc0 (mul_nonneg hu hc1)
        | c0 :: c1 :: c2 :: urest, h012 =>
            simp only [Bool.and_eq_true_iff] at h012
            obtain ⟨h01, hrest⟩ := h012
            simp only [nnOrDisc, Bool.and_eq_true_iff] at h01
            rcases h01 with ⟨⟨h0, h2⟩, h12⟩
            exact p1_weak_nonneg h0 h2 h12 hrest hu
      have h2 : 0 ≤ e2 t u trest := by
        exact leval_nonneg (e := e1 u) ht trest (fun r hr => p1_nonneg (List.all_eq_true.mpr (htre r hr)) hu)
      have heq : e2 t u (urow :: trest) = e1 u urow + t * e2 t u trest := rfl
      rw [heq]
      exact add_nonneg h1 (mul_nonneg ht h2)

theorem okWeak_sound {p : P3} (h : okWeak p = true) {s t u : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) : 0 ≤ e3 s t u p := by
  match p, h with
  | [row], h =>
      have h2 : 0 ≤ e2 t u row := p2_weak_nonneg h ht hu
      have heq : e3 s t u [row] = e2 t u row := by
        change e2 t u row + s * 0 = e2 t u row
        ring
      rw [heq]
      exact h2
  | [], h => simp [okWeak] at h
  | _ :: _ :: _, h => simp [okWeak] at h

open Filter Topology in
theorem weak_slice_nonneg {p : Ex} (hom : p.homogeneous = true)
    (cert : okWeak p.slice.expand = true)
    {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 ≤ p.denote s t u := by
  have pos (a : ℝ) (ha : 0 < a) : 0 ≤ p.denote a t u := by
    rw [Ex.rescale a t u ha p hom]
    exact mul_nonneg (pow_nonneg ha.le _) (by
      rw [← Ex.expand_sound]
      exact okWeak_sound cert zero_le_one (div_nonneg ht ha.le) (div_nonneg hu ha.le))
  have lim : Tendsto (fun a => p.denote a t u) (𝓝[>] s) (𝓝 (p.denote s t u)) :=
    (p.continuousFirst t u).continuousWithinAt
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun a ha => pos a (lt_of_le_of_lt hs ha))

theorem road_of_weak {h : Rates} {o : Origin} {v : FitData} {a b c d : ℤ}
    (hc : okWeak (roadEx h o v a b c d).slice.expand = true) : road h o v a b c d := by
  intro s t u hs ht hu
  have key := weak_slice_nonneg (p := roadEx h o v a b c d) (by rfl) hc hs ht hu
  simp only [roadEx, polyEx_denote, gainEx_denote, denote_add, denote_mul, denote_sq, denote_n, denote_c,
    denote_s, denote_t, denote_u, Nat.cast_ofNat, Nat.cast_zero] at key
  simp only [FitData.form]
  exact key

/-- Two-coefficient weak road certificate: allows the two linear coefficients
`c01` (t^0 u^1) and `c10` (t^1 u^0) to be negative, controlled by the adjacent
positive quadratic coefficients via quadratic discriminant / two-variable SOS. -/
def weak2Row (r0 r1 r2 r0t r1t r2t : P1) (rs : P2)
    (c00 c01 c02 c10 c20 : Int) : Prop :=
  nn c00 = true ∧ nn c02 = true ∧ 0 < c02 ∧ nn c20 = true ∧ 0 < c20 ∧
  r0t.all nn = true ∧ r1t.all nn = true ∧ r2t.all nn = true ∧
  rs.all (fun r => r.all nn) = true ∧
  ((nn c01 = true ∧ nn c10 = true) ∨
   (nn c01 = false ∧ nn c10 = true ∧ c01 * c01 ≤ 4 * c00 * c02) ∨
   (nn c01 = true ∧ nn c10 = false ∧ c10 * c10 ≤ 4 * c00 * c20) ∨
   (nn c01 = false ∧ nn c10 = false ∧ c01 * c01 * c20 + c10 * c10 * c02 ≤ 4 * c00 * c02 * c20))

instance weak2Row_decidable (r0 r1 r2 r0t r1t r2t : P1) (rs : P2)
    (c00 c01 c02 c10 c20 : Int) : Decidable (weak2Row r0 r1 r2 r0t r1t r2t rs c00 c01 c02 c10 c20) := by
  unfold weak2Row
  infer_instance

def okWeak2 (p : P3) : Bool :=
  match p with
  | [r0 :: r1 :: r2 :: rs] =>
      match r0, r1, r2 with
      | c00 :: c01 :: c02 :: r0t, c10 :: r1t, c20 :: r2t =>
          decide (weak2Row r0 r1 r2 r0t r1t r2t rs c00 c01 c02 c10 c20)
      | _, _, _ => false
  | _ => false

private theorem quad_t_nonneg {c0 c1 c2 : Int} {x : ℝ}
    (h0 : nn c0 = true) (h2 : nn c2 = true)
    (hd : c1 * c1 ≤ 4 * c0 * c2) (hx : 0 ≤ x) :
    0 ≤ (c0 : ℝ) + (c1 : ℝ) * x + (c2 : ℝ) * x ^ 2 := by
  have h12 : (nn c1 || decide (c1 * c1 ≤ 4 * c0 * c2)) = true := by
    cases hb : nn c1 with
    | true => simp
    | false =>
        have hd' : decide (c1 * c1 ≤ 4 * c0 * c2) = true := by simpa using hd
        simp [hd']
  have hq := p1_weak_nonneg (c0 := c0) (c1 := c1) (c2 := c2) (urest := [])
    h0 h2 h12 (by decide) hx
  have he : e1 x (c0 :: c1 :: c2 :: []) = (c0 : ℝ) + (c1 : ℝ) * x + (c2 : ℝ) * x ^ 2 := by
    change (c0 : ℝ) + x * ((c1 : ℝ) + x * ((c2 : ℝ) + x * 0)) = _
    ring
  rwa [he] at hq

private theorem quad_uv_nonneg {c00 c01 c10 c02 c20 : Int} {t u : ℝ}
    (h00 : nn c00 = true) (h02 : nn c02 = true) (h02p : 0 < c02)
    (h20 : nn c20 = true) (h20p : 0 < c20)
    (hd : c01 * c01 * c20 + c10 * c10 * c02 ≤ 4 * c00 * c02 * c20)
    (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 ≤ (c00 : ℝ) + (c01 : ℝ) * u + (c10 : ℝ) * t + (c02 : ℝ) * u ^ 2 + (c20 : ℝ) * t ^ 2 := by
  have hc00 : (0 : ℝ) ≤ (c00 : ℝ) := nn_sound c00 h00
  have hc02 : (0 : ℝ) < (c02 : ℝ) := by exact_mod_cast h02p
  have hc20 : (0 : ℝ) < (c20 : ℝ) := by exact_mod_cast h20p
  have hdR : (c01 : ℝ) * (c01 : ℝ) * (c20 : ℝ) + (c10 : ℝ) * (c10 : ℝ) * (c02 : ℝ)
      ≤ 4 * (c00 : ℝ) * (c02 : ℝ) * (c20 : ℝ) := by
    have h := hd
    have hcast : ((c01 * c01 * c20 + c10 * c10 * c02 : Int) : ℝ) ≤
        ((4 * c00 * c02 * c20 : Int) : ℝ) := by exact_mod_cast h
    push_cast at hcast
    linarith only [hcast]
  have hpos : 0 < 4 * (c02 : ℝ) * (c20 : ℝ) := by positivity
  have key : 4 * (c02 : ℝ) * (c20 : ℝ) *
        ((c00 : ℝ) + (c01 : ℝ) * u + (c10 : ℝ) * t + (c02 : ℝ) * u ^ 2 + (c20 : ℝ) * t ^ 2) =
      (c20 : ℝ) * (2 * (c02 : ℝ) * u + (c01 : ℝ)) ^ 2 +
      (c02 : ℝ) * (2 * (c20 : ℝ) * t + (c10 : ℝ)) ^ 2 +
      (4 * (c00 : ℝ) * (c02 : ℝ) * (c20 : ℝ) - (c01 : ℝ) * (c01 : ℝ) * (c20 : ℝ)
        - (c10 : ℝ) * (c10 : ℝ) * (c02 : ℝ)) := by ring
  have hbr : 0 ≤ 4 * (c00 : ℝ) * (c02 : ℝ) * (c20 : ℝ) - (c01 : ℝ) * (c01 : ℝ) * (c20 : ℝ)
      - (c10 : ℝ) * (c10 : ℝ) * (c02 : ℝ) := by linarith
  have hR : 0 ≤ (c20 : ℝ) * (2 * (c02 : ℝ) * u + (c01 : ℝ)) ^ 2 +
      (c02 : ℝ) * (2 * (c20 : ℝ) * t + (c10 : ℝ)) ^ 2 +
      (4 * (c00 : ℝ) * (c02 : ℝ) * (c20 : ℝ) - (c01 : ℝ) * (c01 : ℝ) * (c20 : ℝ)
        - (c10 : ℝ) * (c10 : ℝ) * (c02 : ℝ)) := by
    exact add_nonneg (add_nonneg (mul_nonneg hc20.le (sq_nonneg _)) (mul_nonneg hc02.le (sq_nonneg _))) hbr
  rw [← key] at hR
  exact nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hR) hpos

private theorem p2_weak2_nonneg {row : P2} (h : okWeak2 [row] = true) {t u : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) : 0 ≤ e2 t u row := by
  match row, h with
  | r0 :: r1 :: r2 :: rs, h =>
    match r0, r1, r2, h with
    | c00 :: c01 :: c02 :: r0t, c10 :: r1t, c20 :: r2t, h =>
      simp only [okWeak2] at h
      have hw : weak2Row r0 r1 r2 r0t r1t r2t rs c00 c01 c02 c10 c20 := of_decide_eq_true h
      rcases hw with ⟨hc00, hc02, hc02p, hc20, hc20p, hr0, hr1, hr2, hrs, hm⟩
      have e0 : e1 u (c00 :: c01 :: c02 :: r0t) =
          (c00 : ℝ) + (c01 : ℝ) * u + (c02 : ℝ) * u ^ 2 + u ^ 3 * e1 u r0t := by
        change (c00 : ℝ) + u * ((c01 : ℝ) + u * ((c02 : ℝ) + u * e1 u r0t)) = _
        ring
      have e1r : e1 u (c10 :: r1t) = (c10 : ℝ) + u * e1 u r1t := by
        change (c10 : ℝ) + u * e1 u r1t = _
        rfl
      have e2r : e1 u (c20 :: r2t) = (c20 : ℝ) + u * e1 u r2t := by
        change (c20 : ℝ) + u * e1 u r2t = _
        rfl
      have htail0 : 0 ≤ e1 u r0t := p1_nonneg hr0 hu
      have htail1 : 0 ≤ e1 u r1t := p1_nonneg hr1 hu
      have htail2 : 0 ≤ e1 u r2t := p1_nonneg hr2 hu
      have htail3 : 0 ≤ e2 t u rs := leval_nonneg (e := e1 u) ht rs (fun r hr => p1_nonneg (List.all_eq_true.mp hrs r hr) hu)
      have hsum : e2 t u ((c00 :: c01 :: c02 :: r0t) :: (c10 :: r1t) :: (c20 :: r2t) :: rs) =
          ((c00 : ℝ) + (c01 : ℝ) * u + (c02 : ℝ) * u ^ 2)
          + t * (c10 : ℝ) + t * u * e1 u r1t
          + t ^ 2 * (c20 : ℝ) + t ^ 2 * u * e1 u r2t
          + u ^ 3 * e1 u r0t + t ^ 3 * e2 t u rs := by
        change e1 u (c00 :: c01 :: c02 :: r0t) +
          t * (e1 u (c10 :: r1t) + t * (e1 u (c20 :: r2t) + t * e2 t u rs)) = _
        rw [e0, e1r, e2r]
        ring
      -- all nonnegative tail terms
      have hn1 : 0 ≤ t * u * e1 u r1t := mul_nonneg (mul_nonneg ht hu) htail1
      have hn2 : 0 ≤ t ^ 2 * u * e1 u r2t := mul_nonneg (mul_nonneg (pow_nonneg ht 2) hu) htail2
      have hn3 : 0 ≤ u ^ 3 * e1 u r0t := mul_nonneg (pow_nonneg hu 3) htail0
      have hn4 : 0 ≤ t ^ 3 * e2 t u rs := mul_nonneg (pow_nonneg ht 3) htail3
      rcases hm with ⟨h1, h0⟩ | ⟨h1, h0, hd⟩ | ⟨h1, h0, hd⟩ | ⟨h1, h0, hd⟩
      · have hc1 : (0 : ℝ) ≤ (c01 : ℝ) := nn_sound c01 h1
        have hc10 : (0 : ℝ) ≤ (c10 : ℝ) := nn_sound c10 h0
        have hquad : 0 ≤ (c00 : ℝ) + (c01 : ℝ) * u + (c02 : ℝ) * u ^ 2 := by
          have h0R : (0 : ℝ) ≤ (c00 : ℝ) := nn_sound c00 hc00
          have h2R : (0 : ℝ) ≤ (c02 : ℝ) := nn_sound c02 hc02
          have h1u : 0 ≤ (c01 : ℝ) * u := mul_nonneg hc1 hu
          have h2u : 0 ≤ (c02 : ℝ) * u ^ 2 := mul_nonneg h2R (sq_nonneg u)
          linarith
        have hq : 0 ≤ (c00 : ℝ) + (c01 : ℝ) * u + (c10 : ℝ) * t + (c02 : ℝ) * u ^ 2 + (c20 : ℝ) * t ^ 2 := by
          have hc20R : (0 : ℝ) ≤ (c20 : ℝ) := nn_sound c20 hc20
          have h1t : 0 ≤ (c10 : ℝ) * t := mul_nonneg hc10 ht
          have h2t : 0 ≤ (c20 : ℝ) * t ^ 2 := mul_nonneg hc20R (sq_nonneg t)
          linarith
        rw [hsum]
        linarith only [hq, hn1, hn2, hn3, hn4]
      · -- c01 negative, c10 nonnegative
        have hq1 : 0 ≤ (c00 : ℝ) + (c01 : ℝ) * u + (c02 : ℝ) * u ^ 2 :=
          quad_t_nonneg hc00 hc02 hd hu
        have hc10 : (0 : ℝ) ≤ (c10 : ℝ) := nn_sound c10 h0
        have htpart : 0 ≤ t * (c10 : ℝ) + t ^ 2 * (c20 : ℝ) := by
          have hc20R : (0 : ℝ) ≤ (c20 : ℝ) := nn_sound c20 hc20
          have := mul_nonneg ht hc10
          have h2 := mul_nonneg (pow_nonneg ht 2) hc20R
          linarith
        rw [hsum]
        linarith only [hq1, htpart, hn1, hn2, hn3, hn4]
      · -- c01 nonnegative, c10 negative
        have hq1 : 0 ≤ (c00 : ℝ) + (c10 : ℝ) * t + (c20 : ℝ) * t ^ 2 :=
          quad_t_nonneg hc00 hc20 hd ht
        have hc1 : (0 : ℝ) ≤ (c01 : ℝ) := nn_sound c01 h1
        have hupart : 0 ≤ (c01 : ℝ) * u + (c02 : ℝ) * u ^ 2 := by
          have hc02R : (0 : ℝ) ≤ (c02 : ℝ) := nn_sound c02 hc02
          have := mul_nonneg hu hc1
          have h2 := mul_nonneg (pow_nonneg hu 2) hc02R
          linarith
        rw [hsum]
        linarith only [hq1, hupart, hn1, hn2, hn3, hn4]
      · -- both negative
        have hq : 0 ≤ (c00 : ℝ) + (c01 : ℝ) * u + (c10 : ℝ) * t + (c02 : ℝ) * u ^ 2 + (c20 : ℝ) * t ^ 2 :=
          quad_uv_nonneg hc00 hc02 hc02p hc20 hc20p hd ht hu
        rw [hsum]
        linarith only [hq, hn1, hn2, hn3, hn4]
    | [], _, _, h => simp [okWeak2] at h
    | [_], _, _, h => simp [okWeak2] at h
    | [_, _], _, _, h => simp [okWeak2] at h
    | _ :: _ :: _ :: _, [], _, h => simp [okWeak2] at h
    | _ :: _ :: _ :: _, _ :: _, [], h => simp [okWeak2] at h
  | [], h => simp [okWeak2] at h
  | [_], h => simp [okWeak2] at h
  | [_, _], h => simp [okWeak2] at h

theorem okWeak2_sound {p : P3} (h : okWeak2 p = true) {s t u : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) : 0 ≤ e3 s t u p := by
  match p, h with
  | [row], h =>
      have h2 : 0 ≤ e2 t u row := p2_weak2_nonneg h ht hu
      have heq : e3 s t u [row] = e2 t u row := by
        change e2 t u row + s * 0 = e2 t u row
        ring
      rw [heq]
      exact h2
  | [], h => simp [okWeak2] at h
  | _ :: _ :: _, h => simp [okWeak2] at h

open Filter Topology in
theorem weak2_slice_nonneg {p : Ex} (hom : p.homogeneous = true)
    (cert : okWeak2 p.slice.expand = true)
    {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 ≤ p.denote s t u := by
  have pos (a : ℝ) (ha : 0 < a) : 0 ≤ p.denote a t u := by
    rw [Ex.rescale a t u ha p hom]
    exact mul_nonneg (pow_nonneg ha.le _) (by
      rw [← Ex.expand_sound]
      exact okWeak2_sound cert zero_le_one (div_nonneg ht ha.le) (div_nonneg hu ha.le))
  have lim : Tendsto (fun a => p.denote a t u) (𝓝[>] s) (𝓝 (p.denote s t u)) :=
    (p.continuousFirst t u).continuousWithinAt
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun a ha => pos a (lt_of_le_of_lt hs ha))

theorem road_of_weak2 {h : Rates} {o : Origin} {v : FitData} {a b c d : ℤ}
    (hc : okWeak2 (roadEx h o v a b c d).slice.expand = true) : road h o v a b c d := by
  intro s t u hs ht hu
  have key := weak2_slice_nonneg (p := roadEx h o v a b c d) (by rfl) hc hs ht hu
  simp only [roadEx, polyEx_denote, gainEx_denote, denote_add, denote_mul, denote_sq, denote_n, denote_c,
    denote_s, denote_t, denote_u, Nat.cast_ofNat, Nat.cast_zero] at key
  simp only [FitData.form]
  exact key

/-- Weak3 road certificate: like weak2, but includes the nonnegative quadratic
term `c11 * t * u` (from the first coefficient of the `t^1` tail) in the
two-variable quadratic lower bound.  The remaining `t^1` tail is required
nonnegative, so the full slice polynomial is still nonnegative whenever the
quadratic part is. -/
def weak3Row (r0 r1 r2 r0t r1t r2t : P1) (rs : P2)
    (c00 c01 c02 c10 c11 c20 : Int) : Prop :=
  nn c00 = true ∧ nn c02 = true ∧ 0 < c02 ∧ nn c20 = true ∧ 0 < c20 ∧
  nn c11 = true ∧
  r0t.all nn = true ∧ r1t.all nn = true ∧ r2t.all nn = true ∧
  rs.all (fun r => r.all nn) = true ∧
  ((nn c01 = true ∧ nn c10 = true) ∨
   (nn c01 = false ∧ nn c10 = true ∧ c01 * c01 ≤ 4 * c00 * c02) ∨
   (nn c01 = true ∧ nn c10 = false ∧ c10 * c10 ≤ 4 * c00 * c20) ∨
   (nn c01 = false ∧ nn c10 = false ∧ c01 * c01 * c20 + c10 * c10 * c02 ≤ 4 * c00 * c02 * c20) ∨
   (nn c01 = false ∧ nn c10 = false ∧
      0 < 4 * c02 * c20 - c11 * c11 ∧
      0 ≤ 4 * c20 * c00 - c10 * c10 ∧
      (4 * c20 * c01 - 2 * c11 * c10) * (4 * c20 * c01 - 2 * c11 * c10) ≤
        4 * (4 * c02 * c20 - c11 * c11) * (4 * c20 * c00 - c10 * c10)))

instance weak3Row_decidable (r0 r1 r2 r0t r1t r2t : P1) (rs : P2)
    (c00 c01 c02 c10 c11 c20 : Int) :
    Decidable (weak3Row r0 r1 r2 r0t r1t r2t rs c00 c01 c02 c10 c11 c20) := by
  unfold weak3Row
  infer_instance

def okWeak3 (p : P3) : Bool :=
  match p with
  | [r0 :: r1 :: r2 :: rs] =>
      match r0, r1, r2 with
      | c00 :: c01 :: c02 :: r0t, c10 :: c11 :: r1t, c20 :: r2t =>
          decide (weak3Row r0 r1 r2 r0t r1t r2t rs c00 c01 c02 c10 c11 c20)
      | _, _, _ => false
  | _ => false

private theorem quad_ineq_nonneg {D F G : Int} (hD : 0 < D) (hG : 0 ≤ G)
    (hF : F * F ≤ 4 * D * G) (x : ℝ) :
    0 ≤ (G : ℝ) + (F : ℝ) * x + (D : ℝ) * x ^ 2 := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hGR : (0 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
  have hFR : (F : ℝ) * (F : ℝ) ≤ 4 * (D : ℝ) * (G : ℝ) := by
    have h := hF
    have hcast : ((F * F : Int) : ℝ) ≤ ((4 * D * G : Int) : ℝ) := by exact_mod_cast h
    push_cast at hcast
    linarith only [hcast]
  have hkey : 4 * (D : ℝ) * ((G : ℝ) + (F : ℝ) * x + (D : ℝ) * x ^ 2) =
      (2 * (D : ℝ) * x + (F : ℝ)) ^ 2 + (4 * (D : ℝ) * (G : ℝ) - (F : ℝ) ^ 2) := by ring
  have hsq : 0 ≤ (2 * (D : ℝ) * x + (F : ℝ)) ^ 2 := sq_nonneg _
  have hdisc : 0 ≤ 4 * (D : ℝ) * (G : ℝ) - (F : ℝ) ^ 2 := by linarith
  have hR : 0 ≤ (4 * (D : ℝ)) * ((G : ℝ) + (F : ℝ) * x + (D : ℝ) * x ^ 2) := by
    rw [hkey]
    linarith
  have hpos : 0 < 4 * (D : ℝ) := mul_pos (by norm_num) hDR
  exact nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hR) hpos

private theorem quad_uv3_nonneg {c00 c01 c10 c02 c11 c20 : Int} {t u : ℝ}
    (h20p : 0 < c20)
    (hD : 0 < 4 * c02 * c20 - c11 * c11)
    (hG : 0 ≤ 4 * c20 * c00 - c10 * c10)
    (hF : (4 * c20 * c01 - 2 * c11 * c10) * (4 * c20 * c01 - 2 * c11 * c10) ≤
      4 * (4 * c02 * c20 - c11 * c11) * (4 * c20 * c00 - c10 * c10)) :
    0 ≤ (c00 : ℝ) + (c01 : ℝ) * u + (c10 : ℝ) * t + (c02 : ℝ) * u ^ 2 +
      (c11 : ℝ) * t * u + (c20 : ℝ) * t ^ 2 := by
  have hE : 0 ≤ ((4 * c20 * c00 - c10 * c10 : Int) : ℝ) +
      ((4 * c20 * c01 - 2 * c11 * c10 : Int) : ℝ) * u +
      ((4 * c02 * c20 - c11 * c11 : Int) : ℝ) * u ^ 2 :=
    quad_ineq_nonneg hD hG hF u
  have hsq : 0 ≤ (2 * (c20 : ℝ) * t + (c10 : ℝ) + (c11 : ℝ) * u) ^ 2 := sq_nonneg _
  have hkey : 4 * (c20 : ℝ) * ((c00 : ℝ) + (c01 : ℝ) * u + (c10 : ℝ) * t +
      (c02 : ℝ) * u ^ 2 + (c11 : ℝ) * t * u + (c20 : ℝ) * t ^ 2) =
      (2 * (c20 : ℝ) * t + (c10 : ℝ) + (c11 : ℝ) * u) ^ 2 +
      (((4 * c20 * c00 - c10 * c10 : Int) : ℝ) +
        ((4 * c20 * c01 - 2 * c11 * c10 : Int) : ℝ) * u +
        ((4 * c02 * c20 - c11 * c11 : Int) : ℝ) * u ^ 2) := by
    push_cast
    ring
  have h20R : (0 : ℝ) < (c20 : ℝ) := by exact_mod_cast h20p
  have hR : 0 ≤ (4 * (c20 : ℝ)) * ((c00 : ℝ) + (c01 : ℝ) * u + (c10 : ℝ) * t +
      (c02 : ℝ) * u ^ 2 + (c11 : ℝ) * t * u + (c20 : ℝ) * t ^ 2) := by
    rw [hkey]
    linarith
  have hpos : 0 < 4 * (c20 : ℝ) := mul_pos (by norm_num) h20R
  exact nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hR) hpos

private theorem p2_weak3_nonneg {row : P2} (h : okWeak3 [row] = true) {t u : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) : 0 ≤ e2 t u row := by
  match row, h with
  | r0 :: r1 :: r2 :: rs, h =>
    match r0, r1, r2, h with
    | c00 :: c01 :: c02 :: r0t, c10 :: c11 :: r1t, c20 :: r2t, h =>
      simp only [okWeak3] at h
      have hw : weak3Row r0 r1 r2 r0t r1t r2t rs c00 c01 c02 c10 c11 c20 := of_decide_eq_true h
      rcases hw with ⟨hc00, hc02, hc02p, hc20, hc20p, hc11, hr0, hr1, hr2, hrs, hm⟩
      have e0 : e1 u (c00 :: c01 :: c02 :: r0t) =
          (c00 : ℝ) + (c01 : ℝ) * u + (c02 : ℝ) * u ^ 2 + u ^ 3 * e1 u r0t := by
        change (c00 : ℝ) + u * ((c01 : ℝ) + u * ((c02 : ℝ) + u * e1 u r0t)) = _
        ring
      have e1r : e1 u (c10 :: c11 :: r1t) =
          (c10 : ℝ) + u * ((c11 : ℝ) + u * e1 u r1t) := by
        change (c10 : ℝ) + u * ((c11 : ℝ) + u * e1 u r1t) = _
        rfl
      have e2r : e1 u (c20 :: r2t) = (c20 : ℝ) + u * e1 u r2t := by
        change (c20 : ℝ) + u * e1 u r2t = _
        rfl
      have htail0 : 0 ≤ e1 u r0t := p1_nonneg hr0 hu
      have htail1 : 0 ≤ e1 u r1t := p1_nonneg hr1 hu
      have htail2 : 0 ≤ e1 u r2t := p1_nonneg hr2 hu
      have htail3 : 0 ≤ e2 t u rs := leval_nonneg (e := e1 u) ht rs (fun r hr => p1_nonneg (List.all_eq_true.mp hrs r hr) hu)
      have hsum : e2 t u ((c00 :: c01 :: c02 :: r0t) :: (c10 :: c11 :: r1t) :: (c20 :: r2t) :: rs) =
          ((c00 : ℝ) + (c01 : ℝ) * u + (c02 : ℝ) * u ^ 2)
          + t * (c10 : ℝ) + t * (c11 : ℝ) * u + t * u ^ 2 * e1 u r1t
          + t ^ 2 * (c20 : ℝ) + t ^ 2 * u * e1 u r2t
          + u ^ 3 * e1 u r0t + t ^ 3 * e2 t u rs := by
        change e1 u (c00 :: c01 :: c02 :: r0t) +
          t * (e1 u (c10 :: c11 :: r1t) + t * (e1 u (c20 :: r2t) + t * e2 t u rs)) = _
        rw [e0, e1r, e2r]
        ring
      have hc11R : (0 : ℝ) ≤ (c11 : ℝ) := nn_sound c11 hc11
      have hn11 : 0 ≤ t * (c11 : ℝ) * u := mul_nonneg (mul_nonneg ht hc11R) hu
      have hn1 : 0 ≤ t * u ^ 2 * e1 u r1t := mul_nonneg (mul_nonneg ht (pow_nonneg hu 2)) htail1
      have hn2 : 0 ≤ t ^ 2 * u * e1 u r2t := mul_nonneg (mul_nonneg (pow_nonneg ht 2) hu) htail2
      have hn3 : 0 ≤ u ^ 3 * e1 u r0t := mul_nonneg (pow_nonneg hu 3) htail0
      have hn4 : 0 ≤ t ^ 3 * e2 t u rs := mul_nonneg (pow_nonneg ht 3) htail3
      rcases hm with ⟨h1, h0⟩ | ⟨h1, h0, hd⟩ | ⟨h1, h0, hd⟩ | ⟨h1, h0, hd⟩ | ⟨h1, h0, hD, hG, hF⟩
      · have hc1 : (0 : ℝ) ≤ (c01 : ℝ) := nn_sound c01 h1
        have hc10 : (0 : ℝ) ≤ (c10 : ℝ) := nn_sound c10 h0
        have hc00R : (0 : ℝ) ≤ (c00 : ℝ) := nn_sound c00 hc00
        have hc02R : (0 : ℝ) ≤ (c02 : ℝ) := nn_sound c02 hc02
        have hc20R : (0 : ℝ) ≤ (c20 : ℝ) := nn_sound c20 hc20
        have hq : 0 ≤ (c00 : ℝ) + (c01 : ℝ) * u + (c10 : ℝ) * t +
            (c02 : ℝ) * u ^ 2 + (c11 : ℝ) * t * u + (c20 : ℝ) * t ^ 2 := by
          have h1' : 0 ≤ (c01 : ℝ) * u := mul_nonneg hc1 hu
          have h2' : 0 ≤ (c02 : ℝ) * u ^ 2 := mul_nonneg hc02R (sq_nonneg u)
          have h3' : 0 ≤ (c10 : ℝ) * t := mul_nonneg hc10 ht
          have h4' : 0 ≤ (c11 : ℝ) * t * u := mul_nonneg (mul_nonneg hc11R ht) hu
          have h5' : 0 ≤ (c20 : ℝ) * t ^ 2 := mul_nonneg hc20R (sq_nonneg t)
          linarith only [hc00R, h1', h2', h3', h4', h5']
        rw [hsum]
        linarith only [hq, hn11, hn1, hn2, hn3, hn4]
      · have hq1 : 0 ≤ (c00 : ℝ) + (c01 : ℝ) * u + (c02 : ℝ) * u ^ 2 :=
          quad_t_nonneg hc00 hc02 hd hu
        have hc10 : (0 : ℝ) ≤ (c10 : ℝ) := nn_sound c10 h0
        have hc20R : (0 : ℝ) ≤ (c20 : ℝ) := nn_sound c20 hc20
        have hpart : 0 ≤ t * (c10 : ℝ) + t * (c11 : ℝ) * u + t ^ 2 * (c20 : ℝ) := by
          have ha : 0 ≤ t * (c10 : ℝ) := mul_nonneg ht hc10
          have hb := hn11
          have hc : 0 ≤ t ^ 2 * (c20 : ℝ) := mul_nonneg (pow_nonneg ht 2) hc20R
          linarith only [ha, hb, hc]
        rw [hsum]
        linarith only [hq1, hpart, hn1, hn2, hn3, hn4]
      · have hq1 : 0 ≤ (c00 : ℝ) + (c10 : ℝ) * t + (c20 : ℝ) * t ^ 2 :=
          quad_t_nonneg hc00 hc20 hd ht
        have hc1 : (0 : ℝ) ≤ (c01 : ℝ) := nn_sound c01 h1
        have hc02R : (0 : ℝ) ≤ (c02 : ℝ) := nn_sound c02 hc02
        have hpart : 0 ≤ (c01 : ℝ) * u + t * (c11 : ℝ) * u + (c02 : ℝ) * u ^ 2 := by
          have ha : 0 ≤ (c01 : ℝ) * u := mul_nonneg hc1 hu
          have hb := hn11
          have hc : 0 ≤ (c02 : ℝ) * u ^ 2 := mul_nonneg hc02R (sq_nonneg u)
          linarith only [ha, hb, hc]
        rw [hsum]
        linarith only [hq1, hpart, hn1, hn2, hn3, hn4]
      · have hq : 0 ≤ (c00 : ℝ) + (c01 : ℝ) * u + (c10 : ℝ) * t +
            (c02 : ℝ) * u ^ 2 + (c20 : ℝ) * t ^ 2 :=
          quad_uv_nonneg hc00 hc02 hc02p hc20 hc20p hd ht hu
        rw [hsum]
        linarith only [hq, hn11, hn1, hn2, hn3, hn4]
      · have hq : 0 ≤ (c00 : ℝ) + (c01 : ℝ) * u + (c10 : ℝ) * t +
            (c02 : ℝ) * u ^ 2 + (c11 : ℝ) * t * u + (c20 : ℝ) * t ^ 2 :=
          quad_uv3_nonneg hc20p hD hG hF
        rw [hsum]
        linarith only [hq, hn1, hn2, hn3, hn4]
    | [], _, _, h => simp [okWeak3] at h
    | [_], _, _, h => simp [okWeak3] at h
    | [_, _], _, _, h => simp [okWeak3] at h
    | _ :: _ :: _ :: _, [], _, h => simp [okWeak3] at h
    | _ :: _ :: _ :: _, [_], _, h => simp [okWeak3] at h
    | _ :: _ :: _ :: _, _ :: _ :: _, [], h => simp [okWeak3] at h
  | [], h => simp [okWeak3] at h
  | [_], h => simp [okWeak3] at h
  | [_, _], h => simp [okWeak3] at h

theorem okWeak3_sound {p : P3} (h : okWeak3 p = true) {s t u : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) : 0 ≤ e3 s t u p := by
  match p, h with
  | [row], h =>
      have h2 : 0 ≤ e2 t u row := p2_weak3_nonneg h ht hu
      have heq : e3 s t u [row] = e2 t u row := by
        change e2 t u row + s * 0 = e2 t u row
        ring
      rw [heq]
      exact h2
  | [], h => simp [okWeak3] at h
  | _ :: _ :: _, h => simp [okWeak3] at h

open Filter Topology in
theorem weak3_slice_nonneg {p : Ex} (hom : p.homogeneous = true)
    (cert : okWeak3 p.slice.expand = true)
    {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 ≤ p.denote s t u := by
  have pos (a : ℝ) (ha : 0 < a) : 0 ≤ p.denote a t u := by
    rw [Ex.rescale a t u ha p hom]
    exact mul_nonneg (pow_nonneg ha.le _) (by
      rw [← Ex.expand_sound]
      exact okWeak3_sound cert zero_le_one (div_nonneg ht ha.le) (div_nonneg hu ha.le))
  have lim : Tendsto (fun a => p.denote a t u) (𝓝[>] s) (𝓝 (p.denote s t u)) :=
    (p.continuousFirst t u).continuousWithinAt
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun a ha => pos a (lt_of_le_of_lt hs ha))

theorem road_of_weak3 {h : Rates} {o : Origin} {v : FitData} {a b c d : ℤ}
    (hc : okWeak3 (roadEx h o v a b c d).slice.expand = true) : road h o v a b c d := by
  intro s t u hs ht hu
  have key := weak3_slice_nonneg (p := roadEx h o v a b c d) (by rfl) hc hs ht hu
  simp only [roadEx, polyEx_denote, gainEx_denote, denote_add, denote_mul, denote_sq, denote_n, denote_c,
    denote_s, denote_t, denote_u, Nat.cast_ofNat, Nat.cast_zero] at key
  simp only [FitData.form]
  exact key


end Boost.Chord.Mirror.Expand
