/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Enhanced

namespace Boost.Chord
namespace Mirror

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def priceOK (p : Bool) (d : BTriple) : Bool :=
  if p then (0-d.z).nn && (d.x-d.z).nn && (d.y-d.z).nn
  else (0-d.y).nn && (d.x-d.y).nn && (d.z-d.y).nn

theorem priceOK_ok {i j k : Leg} {U : Triple} {p : Bool} {d : BTriple}
    (hd : d.mem (costs i j k U)) (ok : priceOK p d = true) : cheapest i j k p U := by
  cases p <;> simp only [priceOK, cheapest, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true_iff] at ok ⊢
  · exact ⟨hd.y.le Box.zero_mem ok.1.1,hd.y.le hd.x ok.1.2,hd.y.le hd.z ok.2⟩
  · exact ⟨hd.z.le Box.zero_mem ok.1.1,hd.z.le hd.x ok.1.2,hd.z.le hd.y ok.2⟩

private def slopes (D S : BTrend) (c H b E v : Box) (w : BEdge) : Bool :=
  let rest := H*(v-w.K*E)*(S.ref+b_Trend_eval S (w.P-v) E b)
  let slopeV := H*(S.ref*S.ref)+rest*S.dv-3*c*D.dv
  let slopeE := 3*c*D.de+w.Z*slopeV+H*w.K*(S.ref*S.ref)-rest*S.de
  let slopeB := 3*c*D.db+w.Y*slopeV-rest*S.db
  slopeV.nn && slopeE.nn && slopeB.nn

private theorem slopes_ok {D S : BTrend} {c H b E v : Box} {w : BEdge}
    {D' S' : Trend} {c' H' b' E' v' ref : ℝ} {w' : Edge}
    (hD : D.mem D') (hS : S.mem S') (hc : c.mem c') (hH : H.mem H')
    (hb : b.mem b') (hE : E.mem E') (hv : v.mem v') (hw : w.mem w')
    (b0 : 0 ≤ b') (E0 : 0 ≤ E') (base : 0 < 3*c'*ref-c'^3-H'*w'.P*S'.ref^2)
    (ok : slopes D S c H b E v w = true) :
    screen {D' with ref := ref} S' c' H' b' E' v' w' := by
  simp only [slopes, Bool.and_eq_true_iff] at ok
  have rest := (hH.mul (hv.sub (hw.K.mul hE))).mul
    (hS.ref.add (b_Trend_eval_mem hS (hw.P.sub hv) hE hb))
  have three := Box.three_mem.mul hc
  have gain := ((hH.mul hS.ref.sq).add (rest.mul hS.dv)).sub (three.mul hD.dv)
  have ecoef := (((three.mul hD.de).add (hw.Z.mul gain)).add
    ((hH.mul hw.K).mul hS.ref.sq)).sub (rest.mul hS.de)
  have bcoef := ((three.mul hD.db).add (hw.Y.mul gain)).sub (rest.mul hS.db)
  exact ⟨gain.nonneg ok.1.1,add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg base (mul_nonneg (ecoef.nonneg ok.1.2) E0))
    (mul_nonneg (bcoef.nonneg ok.2) b0)⟩

private theorem ref_eq (d a u o y : Triple) :
    cofDot (d.add y) (a.add y.nbr.half) u o = cofDot d a u o +
      (gradS (d.add y.half) (a.add y.nbr.half.half) u o).dot y := by
  have hz (v : Triple) : v.add ⟨0,0,0⟩ = v := by simp [Triple.add]
  have hd (v : Triple) : v.dot ⟨0,0,0⟩ = 0 := by simp [Triple.dot]
  simpa only [hz, hd, add_zero] using (shifts d a u o y ⟨0,0,0⟩).2

def verify (e g : Box) (i j k : BLeg) (u : BTilt) (w : BEdge) (l : BLamp)
    (d a : BTriple) : Bool :=
  let b := hull 0 w.B
  let E := hull 0 u.L
  let v := hull 0 w.P
  let y := b_change g i j k
  let bright := b_lights l.xyz
  let dim := b_sparks l.xyz
  let r := b_Triple_add d y
  let m := b_Triple_add a (b_Triple_half (b_Triple_nbr y))
  let la := b_lam i.s e w.P v E k.t b
  let eta := j.s-b/2
  let h := b_turn la eta k.t w.P v E b
  let D := b_trend 0 la eta k.t (b_moveD r m h)
  let S := b_trend (b_cofDot r m bright dim) la eta k.t (b_moveS r m bright dim h)
  slopes D S l.c l.H b E v w

theorem verify_ok {e g : Box} {i j k : BLeg} {u : BTilt} {w : BEdge} {l : BLamp}
    {d a : BTriple} {e' g' : ℝ} {i' j' k' : Leg} {u' : Tilt} {w' : Edge} {l' : Lamp}
    (he : e.mem e') (hg : g.mem g') (hi : i.mem i') (hj : j.mem j') (hk : k.mem k')
    (hu : u.mem u') (hw : w.mem w') (hl : l.mem l') (hd : d.mem (groundR e' i' j' k'))
    (ha : a.mem (groundA e' w'.P i' j' k' (groundR e' i' j' k'))) {p : Bool}
    (rule : Rule e' i' j' k') (hend : 0 < endValue e' g' i' j' k' w' l' p)
    (cheap : ∀ x, Sane g' x → cheapest i' j' k' p (hingeU e' g' i' j' k' w' l' p x))
    (hslopes : verify e g i j k u w l d a = true) : Clear e' g' i' j' k' u' w' l' := by
  intro x b E v hx b0 b1 E0 E1 v0 v1 _
  have hb := Box.zero_mem.between hw.B b0 b1
  have hE := Box.zero_mem.between hu.L E0 E1
  have hv := Box.zero_mem.between hw.P v0 v1
  have hy := b_change_mem hx hg hi hj hk
  have hbright := b_lights_mem hl.xyz
  have hdim := b_sparks_mem hl.xyz
  have hr := b_Triple_add_mem hd hy
  have hm := b_Triple_add_mem ha (b_Triple_half_mem (b_Triple_nbr_mem hy))
  have base := hinge rule hx hend (cheap x hx)
  have hla := b_lam_mem hi.s he hw.P hv hE hk.t hb
  have heta := hj.s.sub (hb.div Box.two_mem)
  have hh := b_turn_mem hla heta hk.t hw.P hv hE hb
  have href := b_cofDot_mem hr hm hbright hdim
  rw [ref_eq] at href
  have hD := b_trend_mem Box.zero_mem hla heta hk.t (b_moveD_mem hr hm hh)
  have hS := b_trend_mem href hla heta hk.t (b_moveS_mem hr hm hbright hdim hh)
  exact slopes_ok hD hS hl.c hl.H hb hE hv hw b0 E0 base hslopes


end Mirror
end Boost.Chord
