/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Guard

noncomputable section
namespace Boost.Chord

variable {e r s t C a b d E v : ℝ} {i j k : Leg} {u : Tilt} {w : Edge}

private theorem perimeter_bound (rule : Rule e i j k) (guard : Guard e i j k u w C)
    (shot : Shot e i j k u r s t a b d) (loss : E = k.s^2-d^2) (elo : 0 ≤ E)
    (value : v = a+b-e+E/k.t) : a+b-e+(k.s-d) ≤ v-w.K*E := by
  have ks : 0 < k.s := by linarith only [rule.tk, rule.uk, rule.pos]
  have hdiv : k.s-d ≤ u.L/k.s := by
    apply (le_div_iff₀ ks).2
    linarith only [shot.cut, mul_nonneg shot.base (sub_nonneg.mpr shot.below)]
  have hsum : 2*k.s-u.L/k.s ≤ k.s+d := by linarith only [hdiv]
  have hpos := guard.lower.trans_le hsum
  have hk := guard.kval.trans (sub_le_sub_left (one_div_le_one_div_of_le guard.lower hsum) (1/k.t))
  have hcancel : 1/(k.s+d)*E = k.s-d := by
    rw [loss, one_div, inv_mul_eq_div, div_eq_iff hpos.ne']
    ring
  have hmul := mul_le_mul_of_nonneg_right hk elo
  rw [sub_mul, hcancel, one_div, inv_mul_eq_div] at hmul
  linarith only [value, hmul]

private theorem chord_cap (rule : Rule e i j k) (guard : Guard e i j k u w C)
    (shot : Shot e i j k u r s t a b d) (elo : 0 ≤ k.s^2-d^2) : a+b ≤ C := by
  have ha := mul_nonneg (sub_nonneg.mpr guard.ltL.le) shot.nonneg
  have hb := mul_nonneg (sub_nonneg.mpr guard.ltR.le) shot.nonneg'
  have hsum : (j.t-u.left)*i.s*a+(i.t-u.right)*j.s*b < i.t*j.t*e+u.M := by
    linarith only [shot.chord, mul_nonneg ha (sub_nonneg.mpr shot.side),
      mul_nonneg hb (sub_nonneg.mpr shot.side'), mul_nonneg guard.nn elo,
      mul_nonneg (mul_pos rule.ui rule.uj).le (div_nonneg elo rule.uk.le)]
  have hpos : 0 < i.t*j.t*e+u.M := by
    apply lt_of_le_of_lt _ hsum
    have hi := mul_nonneg ha (shot.nonneg.trans shot.side)
    have hj := mul_nonneg hb (shot.nonneg'.trans shot.side')
    linarith only [hi, hj]
  apply le_of_mul_le_mul_left _ hpos
  linarith only [mul_le_mul_of_nonneg_right guard.limA shot.nonneg,
    mul_le_mul_of_nonneg_right guard.limB shot.nonneg', mul_lt_mul_of_pos_left hsum guard.c]

set_option maxHeartbeats 800000 in
theorem chord_expand (rule : Rule e i j k)
    (shot : Shot e i j k u r s t a b d) (loss : E = k.s^2-d^2) (elo : 0 ≤ E)
    (value : v = a+b-e+E/k.t) :
    (i.t*j.t-j.t*a-i.t*b)*v+(i.t+j.t)*a*b+u.R*E <
      u.M+u.left*a*(2*i.s-a)+u.right*b*(2*j.s-b) := by
  have hdrop := mul_nonneg (add_nonneg (mul_nonneg rule.uj.le shot.nonneg)
    (mul_nonneg rule.ui.le shot.nonneg')) (div_nonneg elo rule.uk.le)
  have hc := shot.chord
  rw [← loss] at hc
  rw [value]
  linarith only [hc, hdrop, congrArg (fun x => j.t*a*x) rule.ti,
    congrArg (fun x => i.t*b*x) rule.tj]

private theorem tangent_bound (rule : Rule e i j k) (guard : Guard e i j k u w C)
    (shot : Shot e i j k u r s t a b d) (elo : 0 ≤ E)
    (value : v = a+b-e+E/k.t)
    (expanded : (i.t*j.t-j.t*a-i.t*b)*v+(i.t+j.t)*a*b+u.R*E <
      u.M+u.left*a*(2*i.s-a)+u.right*b*(2*j.s-b)) :
    (i.t*j.t-j.t*a-i.t*b-u.left*(i.t-e))*v+((i.t+j.t)*a-2*u.right*j.s)*b+u.R*E <
      debt e i u := by
  have hle : a-e ≤ v := by linarith only [value, shot.nonneg', div_nonneg elo rule.uk.le]
  have ht : a*(2*i.s-a) ≤ e*i.t+(i.t-e)*v := by
    linarith only [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr guard.big), sq_nonneg (a-e),
      congrArg (fun x => a*x) rule.ti]
  unfold debt
  linarith only [expanded, mul_le_mul_of_nonneg_left ht guard.l, mul_nonneg guard.r (sq_nonneg b)]

private theorem coeff_pos (rule : Rule e i j k) (guard : Guard e i j k u w C)
    (shot : Shot e i j k u r s t a b d) (cap : a+b ≤ C) :
    0 < i.t*j.t-j.t*a-i.t*b-u.left*(i.t-e) := by
  have hm : 0 ≤ max i.t j.t := rule.ui.le.trans (le_max_left _ _)
  linarith only [guard.guard, mul_le_mul_of_nonneg_left cap hm,
    mul_le_mul_of_nonneg_right (le_max_right i.t j.t) shot.nonneg,
    mul_le_mul_of_nonneg_right (le_max_left i.t j.t) shot.nonneg']

private theorem ordered_bound (rule : Rule e i j k) (guard : Guard e i j k u w C)
    (shot : Shot e i j k u r s t a b d) (ord : u.ordered = true)
    (hsum : ground e k u ≤ a+b)
    (small : ((i.t+j.t)*a-2*u.right*j.s)*b < debt e i u) : b ≤ w.B := by
  have bounds := guard.bound
  rw [if_pos ord] at bounds
  by_contra! hbig
  have ht := (add_pos rule.ui rule.uj).le
  have ha : ground e k u/2 ≤ a := by linarith only [hsum, shot.order ord]
  have hcoef : 0 ≤ (i.t+j.t)*(a-w.B)-2*u.right*j.s := by
    linarith only [bounds.1, mul_le_mul_of_nonneg_left ha ht]
  have hincr := mul_nonneg hcoef (sub_nonneg.mpr hbig.le)
  have hshift := mul_nonneg (mul_nonneg ht guard.b.le) (sub_nonneg.mpr hsum)
  have hdebt := bounds.2
  unfold slope at hdebt
  linarith only [hincr, hshift, hdebt, small]

private theorem unordered_bound (rule : Rule e i j k) (guard : Guard e i j k u w C)
    (shot : Shot e i j k u r s t a b d) (ord : ¬ u.ordered = true)
    (elo : 0 ≤ E) (vlo : 0 ≤ v) (cap : a+b ≤ C)
    (expanded : (i.t*j.t-j.t*a-i.t*b)*v+(i.t+j.t)*a*b+u.R*E <
      u.M+u.left*a*(2*i.s-a)+u.right*b*(2*j.s-b)) : b ≤ w.B := by
  have bounds := guard.bound
  rw [if_neg ord] at bounds
  rw [bounds.1, bounds.2.1] at expanded
  have hc : 0 ≤ i.t*j.t-j.t*a-i.t*b := by
    linarith only [coeff_pos rule guard shot cap, mul_nonneg guard.l (sub_nonneg.mpr guard.big)]
  by_contra! hbig
  have hbound := bounds.2.2.trans (mul_le_mul_of_nonneg_left hbig.le (add_pos rule.ui rule.uj).le)
  linarith only [expanded, mul_nonneg hc vlo, mul_nonneg guard.nn elo,
    mul_le_mul_of_nonneg_right hbound shot.nonneg, mul_nonneg guard.l (sq_nonneg a)]

private theorem fence_bound (rule : Rule e i j k)
    (shot : Shot e i j k u r s t a b d) (bhi : b ≤ w.B) (elo : 0 ≤ E)
    (value : v = a+b-e+E/k.t) :
    fence e i j u w+j.t*(w.P-v) ≤ i.t*j.t-j.t*a-i.t*b-u.left*(i.t-e) := by
  have hsum : a+b ≤ e+v := by linarith only [value, div_nonneg elo rule.uk.le]
  have hmax := mul_le_mul_of_nonneg_right (le_max_left (i.t-j.t) 0) shot.nonneg'
  have hB := mul_le_mul_of_nonneg_left bhi (le_max_right (i.t-j.t) 0)
  unfold fence
  linarith only [hmax, hB, mul_le_mul_of_nonneg_left hsum rule.uj.le]

private theorem band_upper {F : ℝ} (rule : Rule e i j k) (guard : Guard e i j k u w C)
    (blo : 0 ≤ b) (elo : 0 ≤ E) (vlo : 0 ≤ v) (vcap : v ≤ C-ground e k u)
    (hF : fence e i j u w+j.t*(w.P-v) ≤ F)
    (small : F*v+slope e i j k u w*b+u.R*E < debt e i u) :
    v ≤ w.P ∧ v+w.Y*b+w.Z*E ≤ w.P := by
  have hf := lt_of_le_of_lt (mul_nonneg rule.uj.le (vlo.trans vcap)) guard.safe
  have hs := (mul_nonneg hf.le guard.y).trans guard.steal
  have vhi : v ≤ w.P := by
    by_contra! hbig
    have hgap := (mul_le_mul_of_nonneg_left vcap rule.uj.le).trans guard.safe.le
    have hextra := mul_nonneg (sub_nonneg.mpr hbig.le) (sub_nonneg.mpr hgap)
    linarith only [small, guard.height, mul_nonneg guard.nn elo, mul_nonneg hs blo,
      mul_le_mul_of_nonneg_right hF vlo, hextra]
  refine ⟨vhi, le_of_mul_le_mul_left ?_ hf⟩
  have hbase : fence e i j u w ≤ F := by
    linarith only [hF, mul_nonneg rule.uj.le (sub_nonneg.mpr vhi)]
  linarith only [small, guard.height, mul_le_mul_of_nonneg_right hbase vlo,
    mul_le_mul_of_nonneg_right guard.steal blo, mul_le_mul_of_nonneg_right guard.refund elo]

set_option maxHeartbeats 800000 in
theorem guarded_shot (rule : Rule e i j k) (guard : Guard e i j k u w C)
    (shot : Shot e i j k u r s t a b d) :
    Band e i j k u w r s t b (k.s^2-d^2) (a+b-e+(k.s^2-d^2)/k.t) := by
  let E := k.s^2-d^2
  let v := a+b-e+E/k.t
  have loss : E = k.s^2-d^2 := rfl
  have value : v = a+b-e+E/k.t := rfl
  have elo : 0 ≤ E := sub_nonneg.mpr (pow_le_pow_left₀ shot.base shot.below 2)
  have ehi : E ≤ u.L := shot.cut
  have cost := perimeter_bound rule guard shot loss elo value
  have peri : 0 ≤ a+b-e+(k.s-d) := by linarith only [shot.peri]
  have minCost : w.K*E ≤ v := by linarith only [peri, cost]
  have vlo := (mul_nonneg guard.kpos elo).trans minCost
  have cap := chord_cap rule guard shot elo
  have divCap := div_le_div_of_nonneg_right ehi rule.uk.le
  have vcap : v ≤ C-ground e k u := by
    unfold ground
    linarith only [cap, divCap, value]
  have hsum : ground e k u ≤ a+b := by
    unfold ground
    linarith only [vlo, divCap, value]
  have expanded := chord_expand rule shot loss elo value
  have tangent := tangent_bound rule guard shot elo value expanded
  have bhi : b ≤ w.B := by
    by_cases ord : u.ordered = true
    · apply ordered_bound rule guard shot ord hsum
      linarith only [tangent, mul_nonneg (coeff_pos rule guard shot cap).le vlo,
        mul_nonneg guard.nn elo]
    · exact unordered_bound rule guard shot ord elo vlo cap expanded
  have slopeLe : slope e i j k u w ≤ (i.t+j.t)*a-2*u.right*j.s := by
    have ha : ground e k u-w.B ≤ a := by linarith only [hsum, bhi]
    unfold slope
    linarith only [mul_le_mul_of_nonneg_left ha (add_pos rule.ui rule.uj).le]
  have bounds := band_upper rule guard shot.nonneg' elo vlo vcap
    (fence_bound rule shot bhi elo value)
    (lt_of_le_of_lt (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right slopeLe shot.nonneg')) le_rfl) tangent)
  refine ⟨shot.nonneg', bhi, elo, ehi, vlo, bounds.1, minCost, bounds.2,
    a+b-e+(k.s-d), peri, cost, ?_⟩
  have left : i.s-e-(v-E/k.t-b) = i.s-a := by linarith only [value]
  have right : k.s^2-E = d^2 := by linarith only [loss]
  rw [left, right]
  exact shot.price

theorem guarded : Guarded := by
  intro e r s t C i j k u w rule guard aim
  obtain ⟨a, b, d, shot⟩ := aim
  exact ⟨b, _, _, guarded_shot rule guard shot⟩

end Boost.Chord
