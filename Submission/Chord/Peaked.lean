/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Peak
import Submission.Chord.Guarded

noncomputable section
namespace Boost.Chord

variable {e r s t C top a b d E v : ℝ} {i j k : Leg} {u : Tilt} {w : Edge}

private theorem peak_tangent (rule : Rule e i j k) (peak : Peak e i j k u w C top)
    (ha : a ≤ e+v) :
    a*(2*i.s-a) ≤ (e+w.P)*(i.t-w.P)+(i.t-e-2*w.P)*(v-w.P) := by
  linarith only [sq_nonneg (a-(e+w.P)), congrArg (fun x => a*x) rule.ti,
    mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr peak.mid)]

set_option maxHeartbeats 800000 in
private theorem peak_gap (rule : Rule e i j k) (peak : Peak e i j k u w C top)
    (shot : Shot e i j k u r s t a b d) (loss : E = k.s^2-d^2)
    (value : v = a+b-e+E/k.t)
    (band : Band e i j k u ⟨w.B,top,0,0,w.K⟩ r s t b E v) :
    (high e i j u w-j.t*v)*(v-w.P)+(slope e i j k u w-max (i.t-j.t) 0*top)*b+u.R*E < 0 := by
  have hsum : a+b ≤ e+v := by linarith only [value, div_nonneg band.elo rule.uk.le]
  have ha : a ≤ e+v := (le_add_of_nonneg_right band.blo).trans hsum
  have hlow : ground e k u-w.B ≤ a := by
    have bhi : b ≤ w.B := band.bhi
    unfold ground
    linarith only [value, band.vlo, div_le_div_of_nonneg_right band.ehi rule.uk.le, bhi]
  have hsl : slope e i j k u w ≤ (i.t+j.t)*a-2*u.right*j.s := by
    unfold slope
    exact sub_le_sub (mul_le_mul_of_nonneg_left hlow (add_pos rule.ui rule.uj).le) le_rfl
  have hcoef : j.t*(i.t-e-v)*v-max (i.t-j.t) 0*top*b ≤ (i.t*j.t-j.t*a-i.t*b)*v := by
    have vtop : v ≤ top := band.vhi
    have hmax := mul_le_mul_of_nonneg_right (le_max_left (i.t-j.t) 0) band.vlo
    have htop := mul_le_mul_of_nonneg_left vtop (le_max_right (i.t-j.t) 0)
    linarith only [mul_le_mul_of_nonneg_right (hmax.trans htop) band.blo,
      mul_le_mul_of_nonneg_left hsum (mul_nonneg rule.uj.le band.vlo)]
  unfold high
  linarith only [chord_expand rule shot loss band.elo value, hcoef, peak.height,
    mul_le_mul_of_nonneg_left (peak_tangent rule peak ha) peak.guard.l,
    mul_le_mul_of_nonneg_right hsl band.blo, mul_nonneg peak.guard.r (sq_nonneg b)]

private theorem peak_upper (rule : Rule e i j k) (peak : Peak e i j k u w C top)
    (band : Band e i j k u ⟨w.B,top,0,0,w.K⟩ r s t b E v)
    (gap : (high e i j u w-j.t*v)*(v-w.P)+
      (slope e i j k u w-max (i.t-j.t) 0*top)*b+u.R*E < 0) :
    v ≤ w.P ∧ v+w.Y*b+w.Z*E ≤ w.P := by
  have htop : v ≤ top := band.vhi
  have hv := lt_of_le_of_lt (mul_le_mul_of_nonneg_left htop rule.uj.le) peak.safe
  have hpos := lt_of_le_of_lt (mul_nonneg rule.uj.le band.vlo) hv
  have hbonus := le_sub_iff_add_le.mpr peak.bonus
  have hsl := (mul_nonneg hpos.le peak.y).trans hbonus
  have vhi : v ≤ w.P := by
    by_contra! hbig
    linarith only [gap, mul_nonneg (sub_nonneg.mpr hv.le) (sub_nonneg.mpr hbig.le),
      mul_nonneg hsl band.blo, mul_nonneg peak.guard.nn band.elo]
  refine ⟨vhi, le_of_mul_le_mul_left ?_ hpos⟩
  linarith only [gap, mul_le_mul_of_nonneg_right hbonus band.blo,
    mul_le_mul_of_nonneg_right peak.refund band.elo,
    mul_nonneg (mul_nonneg rule.uj.le band.vlo) (sub_nonneg.mpr vhi)]

theorem peaked : Peaked := by
  intro e r s t C top i j k u w rule peak aim
  obtain ⟨a, b, d, shot⟩ := aim
  have band := guarded_shot rule peak.guard shot
  have bounds := peak_upper rule peak band (peak_gap rule peak shot rfl rfl band)
  exact ⟨b, _, _, band.blo, band.bhi, band.elo, band.ehi, band.vlo, bounds.1,
    band.min, bounds.2, band.price⟩

end Boost.Chord
