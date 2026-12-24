/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Defend
import Submission.Chord.Scenic
import Submission.Chord.Choose
import Submission.Chord.Peaked
import Submission.Chord.Origin
import Submission.Chord.Screened
import Submission.Chord.Scalar
import Submission.Chord.Cleaned

noncomputable section
namespace Boost.Chord
namespace SavedProof

variable {e g Q : ℝ} {i j k : Leg} {a b c : Tip}

private lemma cycleRule (h : Rule e i j k) : Rule e j k i := by
  refine ⟨h.pos, ?_, ?_, h.tj, h.tk, h.ti, h.uj, h.uk, h.ui, ?_, ?_, h.mi, h.fj, h.fk, h.fi⟩
  · linarith only [h.total]
  · linarith only [h.cap]
  · rw [h.mj, add_comm i.f]
  · rw [h.mk', add_comm i.f]

private lemma swapRule (h : Rule e i j k) : Rule e i k j := by
  refine ⟨h.pos, ?_, ?_, h.ti, h.tk, h.tj, h.ui, h.uk, h.uj, ?_, h.mk', h.mj, h.fi, h.fk, h.fj⟩
  · linarith only [h.total]
  · linarith only [h.cap]
  · rw [h.mi, add_comm j.f]

private lemma nonneg (r : Res e Q i j k a b c) (hf : 0 < i.f) (hj : 0 < j.t)
    (hk : 0 < k.t) (hu : 0 ≤ a.U) : 0 ≤ a.x := by
  have he : 0 ≤ a.E := r.loss.symm ▸ sub_nonneg.mpr (pow_le_pow_left₀ r.d0 r.ds 2)
  rw [r.cost]
  exact add_nonneg (mul_nonneg hf.le hu) (mul_nonneg (mul_pos (mul_pos hj hk) (pow_pos hf 2)).le he)

private def Radius (e : ℝ) (i j k : Leg) (a b c : Tip) :=
  a.r = norm e i j k + (a.x+b.x+c.x) + (a.x/i.f-b.x/j.f-c.x/k.f)/i.t

private lemma swapRadius (h : Rule e i j k) (r : Radius e i j k a b c) :
    Radius e i k j a c b := by
  unfold Radius at *
  rw [r, (nominal h).1, (nominal (swapRule h)).1]
  unfold nom var
  ring

private structure Ready (e g : ℝ) (i j k : Leg) (a b c : Tip) : Prop where
  rule : Rule e i j k
  sane : Sane g ⟨a.x,b.x,c.x⟩
  ra : Radius e i j k a b c
  rb : Radius e j k i b c a
  rc : Radius e k i j c a b

private lemma cycleReady (r : Ready e g i j k a b c) : Ready e g j k i b c a := by
  refine ⟨cycleRule r.rule, ⟨r.sane.hy,r.sane.hz,r.sane.hx,?_⟩, r.rb, r.rc, r.ra⟩
  change b.x+c.x+a.x ≤ g
  rw [add_comm _ a.x, ← add_assoc]
  exact r.sane.h

private lemma swapReady (r : Ready e g i j k a b c) : Ready e g i k j a c b := by
  refine ⟨swapRule r.rule, ⟨r.sane.hx,r.sane.hz,r.sane.hy,?_⟩, swapRadius r.rule r.ra,
    swapRadius (cycleRule (cycleRule r.rule)) r.rc, swapRadius (cycleRule r.rule) r.rb⟩
  change a.x+c.x+b.x ≤ g
  rw [add_right_comm]
  exact r.sane.h

private lemma block {u : Tilt} (r : Ready e g i j k a b c) (defense : Defense e g i j k u)
    (aim : Aim e i j k u a.r b.r c.r) : False := by
  obtain ⟨w,C,l,guard,shine,clear⟩ := defense
  have hit : ∃ z E v, Band e i j k u w a.r b.r c.r z E v := by
    rcases guard with h | ⟨top,h⟩
    · exact guarded r.rule h aim
    · exact peaked r.rule h aim
  obtain ⟨d,E,v,band⟩ := hit
  have hc := clear r.rule _ d E v r.sane band.blo band.bhi band.elo band.ehi band.vlo band.vhi band.min
  apply cleaned nominal shifts screened scalar (u := u) r.rule shine hc
  have ra := r.ra
  have rb := r.rb
  have rc := r.rc
  unfold Radius at ra rb rc
  rw [ra, rb, rc] at band
  dsimp only [groundR, Triple.add, change, wave, Triple.sum]
  convert band using 1 <;> ring

private lemma prepare (h : Rule e i j k) (s : Scene e Q i j k a b c)
    (small : var e i j k - Q < g) : Ready e g i j k a b c := by
  obtain ⟨ua,ub,uc,total,ra,rb,rc⟩ := valid h s
  rw [total] at small
  refine ⟨h, ⟨nonneg s.ri h.fi h.uj h.uk ua, nonneg s.rj h.fj h.uk h.ui ub,
    nonneg s.rk h.fk h.ui h.uj uc, small.le⟩, ?_, ?_, ?_⟩
  · unfold Radius
    rw [(nominal h).1, ra]
  · unfold Radius
    rw [(nominal (cycleRule h)).1, rb, show var e j k i = var e i j k by unfold var; ring]
    ring
  · unfold Radius
    rw [(nominal (cycleRule (cycleRule h))).1, rc,
      show var e k i j = var e i j k by unfold var; ring]
    ring

end SavedProof

open SavedProof

theorem saved : Saved := by
  intro X _ _ P h A B C e g i j k rule reach diag hi hj hk
  obtain ⟨o,Q,a,b,c,ra,rb,rc,s⟩ := scenic P h A B C rule diag hi hj hk
  refine ⟨o, ?_⟩
  rw [← ra, ← rb, ← rc, ← s.avg, le_sub_comm]
  rcases reach with hg | ⟨p,hg,fit,d0,d2,d1,d3⟩
  · obtain ⟨ua,ub,uc,total,_⟩ := valid rule s
    rw [total]
    exact hg.trans (add_nonneg (add_nonneg (nonneg s.ri rule.fi rule.uj rule.uk ua)
      (nonneg s.rj rule.fj rule.uk rule.ui ub)) (nonneg s.rk rule.fk rule.ui rule.uj uc))
  apply hg.trans
  by_contra! small
  have ready := prepare rule s small
  rcases attack flip_test rule s fit small with aim | aim | aim | aim
  · exact block (cycleReady (swapReady ready)) d0 aim
  · exact block ready d2 aim
  · exact block (swapReady ready) d1 aim
  · exact block (cycleReady (cycleReady ready)) d3 aim

end Boost.Chord
