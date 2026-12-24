/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Tests

noncomputable section
open OAI.HyperbolicObstruction
open scoped Matrix

namespace Boost.Chord.Axes

variable {X : Type} [MetricSpace X] (T : ConeData X)

private theorem parallel_left {u v : X} (huv : T.Opposite u v) : T.Parallel u v u := by
  unfold ConeData.Parallel
  rw [T.pairing_self, T.pairing_comm v u, huv.2, add_neg_cancel]

private theorem parallel_right {u v : X} (huv : T.Opposite u v) : T.Parallel u v v := by
  exact (parallel_left T (huv.symm T)).symm T

private theorem parallel_scale {u v x : X} (hx : T.Parallel u v x) {r : ℝ} (hr : 0 ≤ r) :
    T.Parallel u v (T.scale r x) := by
  unfold ConeData.Parallel at *
  rw [T.pairing_scale_right hr, T.pairing_scale_right hr, ← mul_add, hx, mul_zero]

private theorem parallel_unscale {u v x : X} {r : ℝ} (hr : 0 < r)
    (hx : T.Parallel u v (T.scale r x)) : T.Parallel u v x := by
  unfold ConeData.Parallel at *
  rw [T.pairing_scale_right hr.le, T.pairing_scale_right hr.le, ← mul_add] at hx
  exact (mul_eq_zero.mp hx).resolve_left hr.ne'

private theorem parallel_flip (h : CATZero X) {u v a b : X} (hab : T.Opposite a b)
    (ha : T.Parallel u v a) (hb : T.Parallel u v b) : T.Parallel a b u ∧ T.Parallel a b v := by
  have hu := T.opposite_pairing h hab u
  have hv := T.opposite_pairing h hab v
  unfold ConeData.Parallel at *
  rw [T.pairing_comm u a, T.pairing_comm v a] at ha
  rw [T.pairing_comm u b, T.pairing_comm v b] at hb
  constructor <;> linarith

private theorem parallel_move (h : CATZero X) {u v x y : X} (huv : T.Opposite u v)
    (hx : T.Parallel u v x) (hy : T.Parallel u v y) {r : ℝ} (hr : 0 ≤ r) :
    T.Parallel u v (T.translate h x r y) := by
  refine le_antisymm (T.opposite_pairing h huv _) ?_
  have hu := T.pairing_translate_ge h x y u hr
  have hv := T.pairing_translate_ge h x y v hr
  unfold ConeData.Parallel at hx hy
  linarith [congrArg (r * ·) hx]

private theorem signed_move (h : CATZero X) {u v a b y : X}
    (huv : T.Opposite u v) (hab : T.Opposite a b)
    (hu : T.Parallel a b u) (hv : T.Parallel a b v)
    (hy : T.Parallel u v y) (hy' : T.Parallel a b y) (r : ℝ) :
    ∃ w, T.Parallel u v w ∧ T.Parallel a b w ∧ ∀ x, T.Parallel u v x →
      T.pairing x w = T.pairing x y + r * T.pairing x u := by
  rcases le_total 0 r with hr | hr
  · refine ⟨_, T.parallel_translate h huv hy hr, parallel_move T h hab hu hy' hr, ?_⟩
    intro x hx
    rw [T.pairing_translate h huv hx hy hr, T.pairing_comm u x]
  · have hr' := neg_nonneg.mpr hr
    refine ⟨_, (T.parallel_translate h (huv.symm T) (hy.symm T) hr').symm T,
      parallel_move T h hab hv hy' hr', ?_⟩
    intro x hx
    rw [T.pairing_translate h (huv.symm T) (hx.symm T) (hy.symm T) hr', T.pairing_comm x u]
    unfold ConeData.Parallel at hx
    linear_combination -r * hx

abbrev Coords := Fin 3 → ℝ

def Represents (P : X → Prop) (o a b c : X) (r : Coords) (y : X) : Prop :=
  P y ∧ ∀ x, P x → T.pairing x y = (1 - r 0 - r 1 - r 2) * T.pairing x o +
    r 0 * T.pairing x a + r 1 * T.pairing x b + r 2 * T.pairing x c

private theorem axis_coeff {a b x : X} {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hx : T.Parallel (T.scale (1-t) a) (T.scale t b) x) (s r : ℝ) :
    (s / (1-t) - r / t) * T.pairing x (T.scale (1-t) a) =
      s * T.pairing x a + r * T.pairing x b := by
  have hp := sub_pos.mpr ht'
  unfold ConeData.Parallel at hx
  rw [T.pairing_comm _ x, T.pairing_comm (T.scale t b) x,
    T.pairing_scale_right hp.le, T.pairing_scale_right ht.le] at hx
  rw [T.pairing_scale_right hp.le, sub_mul, div_mul_eq_mul_div, mul_left_comm s,
    mul_div_cancel_left₀ _ hp.ne']
  rw [eq_neg_of_add_eq_zero_left hx, mul_neg, ← mul_assoc (r / t), div_mul_cancel₀ _ ht.ne',
    sub_neg_eq_add]

theorem representations (h : CATZero X) {o z a b c : X} {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hoz : T.Opposite o z) (hab : T.Opposite (T.scale (1-t) a) (T.scale t b))
    (ha : T.Parallel o z a) (hb : T.Parallel o z b) (hc : T.Parallel o z c)
    (hc' : T.Parallel (T.scale (1-t) a) (T.scale t b) c) :
    ∃ P : X → Prop, P o ∧ P a ∧ P b ∧ P c ∧
      ∀ r : Coords, 0 ≤ r 2 → ∃ y, Represents T P o a b c r y := by
  have hp := sub_pos.mpr ht'
  have hv := parallel_scale T ha hp.le
  have hw := parallel_scale T hb ht.le
  obtain ⟨ho, hz⟩ := parallel_flip T h hab hv hw
  refine ⟨fun x => T.Parallel o z x ∧ T.Parallel (T.scale (1-t) a) (T.scale t b) x,
    ⟨parallel_left T hoz, ho⟩, ⟨ha, parallel_unscale T hp (parallel_left T hab)⟩,
    ⟨hb, parallel_unscale T ht (parallel_right T hab)⟩, ⟨hc, hc'⟩, ?_⟩
  intro r hr
  obtain ⟨y, hy, hy', ey⟩ := signed_move T h hab hoz hv hw (parallel_scale T hc' hr)
    (parallel_scale T hc hr) (r 0 / (1-t) - r 1 / t)
  obtain ⟨w, hw₁, hw₂, ew⟩ := signed_move T h hoz hab ho hz hy' hy (1 - r 0 - r 1 - r 2)
  refine ⟨w, ⟨hw₁, hw₂⟩, ?_⟩
  intro x hx
  rw [ew x hx.1, ey x hx.2, axis_coeff T ht ht' hx.2, T.pairing_scale_right hr]
  ring

end Boost.Chord.Axes
