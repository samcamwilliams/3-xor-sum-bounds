/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Scene

noncomputable section
namespace Boost.Chord
namespace ValidProof

variable {e Q : ℝ} {i j k : Leg} {a b c : Tip}

private lemma rotate (h : Rule e i j k) : Rule e j k i := by
  refine ⟨h.pos, ?_, ?_, h.tj, h.tk, h.ti, h.uj, h.uk, h.ui, ?_, ?_, h.mi, h.fj, h.fk, h.fi⟩
  · linarith only [h.total]
  · linarith only [h.cap]
  · rw [h.mj, add_comm i.f]
  · rw [h.mk', add_comm i.f]

private lemma cycleScene (h : Scene e Q i j k a b c) : Scene e Q j k i b c a := by
  refine ⟨?_, h.rj, h.rk, h.ri, h.pj, h.pk, h.pi⟩
  linarith only [h.avg]

private lemma cut_bound {x q e : ℝ} (hq : 0 ≤ q) (hqx : q ≤ x) :
    (2*x-e) * min e (x-q) ≤ x^2-q^2 := by
  rcases le_total e (x-q) with he | he
  · rw [min_eq_left he]
    linarith only [(sq_le_sq₀ hq (show 0 ≤ x-e by linarith)).mpr (by linarith)]
  · rw [min_eq_right he]
    linarith only [mul_nonneg (sub_nonneg.mpr hqx) (sub_nonneg.mpr he)]

private lemma cut_sum {x y z p q d e : ℝ} (hp : p ≤ y) (hq : q ≤ x) (hd : d ≤ z)
    (hs : p+q+d ≤ 2) (he : e = x+y+z-2) (he0 : 0 < e) :
    e ≤ min e (x-q) + min e (y-p) + min e (z-d) := by
  simp only [min_def]
  split_ifs <;> linarith

set_option maxHeartbeats 800000 in
private lemma scaled_gap (h : Rule e i j k) (s : Scene e Q i j k a b c) :
    a.U = j.t*b.D+k.t*c.D - (j.f+k.f)*
      (i.t*j.t*k.t*e-j.t*k.t*a.E-k.t*i.t*b.E-i.t*j.t*c.E)/2 := by
  rw [s.ri.gap, h.mi]
  linear_combination
    (j.f+k.f)*j.t*k.t/2 * mul_div_cancel₀ a.E h.ui.ne' +
    (j.f+k.f)*k.t*i.t/2 * mul_div_cancel₀ b.E h.uj.ne' +
    (j.f+k.f)*i.t*j.t/2 * mul_div_cancel₀ c.E h.uk.ne'

set_option maxHeartbeats 800000 in
private lemma gap_nonneg (h : Rule e i j k) (s : Scene e Q i j k a b c) : 0 ≤ a.U := by
  obtain ⟨p,q,hp0,hp,hq0,hq,hs,probe,_⟩ := s.pi j.t k.t h.uj h.uk
  have hb := hp.trans s.rj.ds
  have hc := hq.trans s.rk.ds
  have cutA := cut_bound (e := e) s.ri.d0 s.ri.ds
  have cutB := cut_bound (e := e) hp0 hb
  have cutC := cut_bound (e := e) hq0 hc
  rw [← h.ti] at cutA
  rw [← h.tj] at cutB
  rw [← h.tk] at cutC
  have cuts := cut_sum hb hc s.ri.ds hs (show e = k.s+j.s+i.s-2 by linarith only [h.total]) h.pos
  have loss : i.t*j.t*k.t*e-j.t*k.t*a.E-k.t*i.t*b.E-i.t*j.t*c.E ≤
      i.t*(j.t*(c.d^2-q^2)+k.t*(b.d^2-p^2)) := by
    rw [s.ri.loss, s.rj.loss, s.rk.loss]
    linear_combination
      mul_le_mul_of_nonneg_left cutA (mul_nonneg h.uj.le h.uk.le) +
      mul_le_mul_of_nonneg_left cutB (mul_nonneg h.uk.le h.ui.le) +
      mul_le_mul_of_nonneg_left cutC (mul_nonneg h.ui.le h.uj.le) +
      mul_le_mul_of_nonneg_left cuts (mul_nonneg (mul_nonneg h.ui.le h.uj.le) h.uk.le)
  rw [scaled_gap h s]
  rw [h.mi] at probe
  linear_combination probe / 2 + mul_le_mul_of_nonneg_left loss (add_pos h.fj h.fk).le / 2

private lemma scaled_cost (h : Rule e i j k) (s : Scene e Q i j k a b c) :
    a.x/i.f = a.U+j.t*k.t*i.f*a.E := by
  rw [s.ri.cost, div_eq_iff h.fi.ne']
  ring

set_option maxHeartbeats 1600000 in
private lemma radius (h : Rule e i j k) (s : Scene e Q i j k a b c) :
    i.t*(a.r-nom e Q i j k) = a.x/i.f-b.x/j.f-c.x/k.f := by
  have h' := rotate h
  have h'' := rotate h'
  have s' := cycleScene s
  have s'' := cycleScene s'
  have hr : a.r = j.m*c.d^2+k.m*b.d^2-Q-2*a.D := by linarith only [s.ri.dd]
  rw [scaled_cost h s, scaled_cost h' s', scaled_cost h'' s'',
    scaled_gap h s, scaled_gap h' s', scaled_gap h'' s'', hr, nom,
    s.ri.loss, s.rj.loss, s.rk.loss, h.mj, h.mk']
  ring

set_option maxHeartbeats 2000000 in
private lemma variance_eq (h : Rule e i j k) (s : Scene e Q i j k a b c)
    (ra : i.t*(a.r-nom e Q i j k) = a.x/i.f-b.x/j.f-c.x/k.f)
    (rb : j.t*(b.r-nom e Q j k i) = b.x/j.f-c.x/k.f-a.x/i.f)
    (rc : k.t*(c.r-nom e Q k i j) = c.x/k.f-a.x/i.f-b.x/j.f) :
    var e i j k-Q = a.x+b.x+c.x := by
  have avg := s.avg
  have cap := h.cap
  unfold nom at ra rb rc
  unfold var
  rw [h.mi, h.mj, h.mk'] at avg cap ⊢
  rw [h.mj, h.mk'] at ra
  rw [h.mk', h.mi] at rb
  rw [h.mi, h.mj] at rc
  linear_combination
    -(j.f+k.f)/2 * ra - (k.f+i.f)/2 * rb - (i.f+j.f)/2 * rc - avg/2 + Q/2 * cap +
    mul_div_cancel₀ a.x h.fi.ne' + mul_div_cancel₀ b.x h.fj.ne' + mul_div_cancel₀ c.x h.fk.ne'

end ValidProof

open ValidProof

theorem valid : Valid := by
  intro e Q i j k a b c h s
  have h' := rotate h
  have h'' := rotate h'
  have s' := cycleScene s
  have s'' := cycleScene s'
  have ra := radius h s
  have rb := radius h' s'
  have rc := radius h'' s''
  have hv := variance_eq h s ra rb rc
  refine ⟨gap_nonneg h s, gap_nonneg h' s', gap_nonneg h'' s'', hv, ?_, ?_, ?_⟩
  · rw [← ra, mul_div_cancel_left₀ _ h.ui.ne', ← hv, nom, nom]
    ring
  · rw [← rb, mul_div_cancel_left₀ _ h.uj.ne', ← hv, nom, nom]
    ring
  · rw [← rc, mul_div_cancel_left₀ _ h.uk.ne', ← hv, nom, nom]
    ring

end Boost.Chord
