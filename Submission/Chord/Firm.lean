/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Scan
import Submission.Chord.Hinge

namespace Boost.Chord.Mirror

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

private def b_endY (i j k : BLeg) (g : Box) (p : Bool) : BTriple :=
  if p then
    ⟨g*(1-1/(i.t*k.f)),g*(1-1/(j.t*k.f)),g*(1+1/(k.t*k.f))⟩
  else
    ⟨g*(1-1/(i.t*j.f)),g*(1+1/(j.t*j.f)),g*(1-1/(k.t*j.f))⟩

private theorem b_endY_mem {i j k : BLeg} {g : Box} {i' j' k' : Leg} {g' : ℝ}
    (hi : i.mem i') (hj : j.mem j') (hk : k.mem k') (hg : g.mem g') (p : Bool) :
    (b_endY i j k g p).mem (endY i' j' k' g' p) := by
  have heq : endY i' j' k' g' p = if p then
      ⟨g'*(1-1/(i'.t*k'.f)),g'*(1-1/(j'.t*k'.f)),g'*(1+1/(k'.t*k'.f))⟩
    else
      ⟨g'*(1-1/(i'.t*j'.f)),g'*(1+1/(j'.t*j'.f)),g'*(1-1/(k'.t*j'.f))⟩ := by
    cases p <;> simp only [endY, change, wave, Triple.sum, Bool.false_eq_true, ↓reduceIte,
      div_eq_mul_inv, mul_inv_rev] <;> congr 1 <;> ring
  rw [heq]
  cases p
  · exact ⟨hg.mul (Box.one_mem.sub (Box.one_mem.div (hi.t.mul hj.f))),
      hg.mul (Box.one_mem.add (Box.one_mem.div (hj.t.mul hj.f))),
      hg.mul (Box.one_mem.sub (Box.one_mem.div (hk.t.mul hj.f)))⟩
  · exact ⟨hg.mul (Box.one_mem.sub (Box.one_mem.div (hi.t.mul hk.f))),
      hg.mul (Box.one_mem.sub (Box.one_mem.div (hj.t.mul hk.f))),
      hg.mul (Box.one_mem.add (Box.one_mem.div (hk.t.mul hk.f)))⟩

private def b_scale (s : Box) (v : BTriple) : BTriple := ⟨s*v.x,s*v.y,s*v.z⟩

private theorem b_scale_mem {s : Box} {v : BTriple} {s' : ℝ} {v' : Triple}
    (hs : s.mem s') (hv : v.mem v') : (b_scale s v).mem (Triple.scale s' v') :=
  ⟨hs.mul hv.x,hs.mul hv.y,hs.mul hv.z⟩

private def b_midU (r₁ a₁ r₂ a₂ u o : BTriple) (c H P : Box) : BTriple :=
  let r := b_Triple_half (b_Triple_add r₁ r₂)
  let a := b_Triple_half (b_Triple_add a₁ a₂)
  let s := b_cofDot r₁ a₁ u o + b_cofDot r₂ a₂ u o
  b_Triple_sub (b_scale (3*c) (b_gradD r a)) (b_scale (H*P*s) (b_gradS r a u o))

private theorem b_midU_mem {r₁ a₁ r₂ a₂ u o : BTriple} {c H P : Box}
    {R₁ A₁ R₂ A₂ U O : Triple} {C H' P' : ℝ}
    (hr₁ : r₁.mem R₁) (ha₁ : a₁.mem A₁) (hr₂ : r₂.mem R₂) (ha₂ : a₂.mem A₂)
    (hu : u.mem U) (ho : o.mem O) (hc : c.mem C) (hH : H.mem H') (hP : P.mem P') :
    (b_midU r₁ a₁ r₂ a₂ u o c H P).mem (midU R₁ A₁ R₂ A₂ U O C H' P') := by
  have hr := b_Triple_half_mem (b_Triple_add_mem hr₁ hr₂)
  have ha := b_Triple_half_mem (b_Triple_add_mem ha₁ ha₂)
  have hs := (b_cofDot_mem hr₁ ha₁ hu ho).add (b_cofDot_mem hr₂ ha₂ hu ho)
  exact b_Triple_sub_mem (b_scale_mem (Box.three_mem.mul hc) (b_gradD_mem hr ha))
    (b_scale_mem ((hH.mul hP).mul hs) (b_gradS_mem hr ha hu ho))

private def b_costs (i j k : BLeg) (U : BTriple) : BTriple :=
  let a := U.x/i.t
  let b := U.y/j.t
  let c := U.z/k.t
  let s := b_Triple_sum U
  ⟨s+(a-b-c)/i.f,s+(b-c-a)/j.f,s+(c-a-b)/k.f⟩

private def b_cheapest (i j k : BLeg) (p : Bool) (U : BTriple) : Bool :=
  let d := b_costs i j k U
  if p then (0-d.z).nn && (d.x-d.z).nn && (d.y-d.z).nn
  else (0-d.y).nn && (d.x-d.y).nn && (d.z-d.y).nn

private theorem b_cheapest_ok {i j k : BLeg} {U : BTriple} {p : Bool}
    {i' j' k' : Leg} {U' : Triple} (hi : i.mem i') (hj : j.mem j') (hk : k.mem k')
    (hU : U.mem U') (ok : b_cheapest i j k p U = true) : cheapest i' j' k' p U' := by
  have ha := hU.x.div hi.t
  have hb := hU.y.div hj.t
  have hc := hU.z.div hk.t
  have hs := b_Triple_sum_mem hU
  have hd : (b_costs i j k U).mem (costs i' j' k' U') :=
    ⟨hs.add (((ha.sub hb).sub hc).div hi.f),hs.add (((hb.sub hc).sub ha).div hj.f),
      hs.add (((hc.sub ha).sub hb).div hk.f)⟩
  cases p <;> simp only [b_cheapest, cheapest, Bool.false_eq_true, ↓reduceIte,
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

def firm (e g : Box) (i j k : BLeg) (u : BTilt) (w : BEdge) (l : BLamp)
    (d a : BTriple) (p : Bool) : Bool :=
  let b := hull 0 w.B
  let E := hull 0 u.L
  let v := hull 0 w.P
  let y := b_change g i j k
  let z := b_endY i j k g p
  let bright := b_lights l.xyz
  let dim := b_sparks l.xyz
  let r := b_Triple_add d y
  let m := b_Triple_add a (b_Triple_half (b_Triple_nbr y))
  let re := b_Triple_add d z
  let me := b_Triple_add a (b_Triple_half (b_Triple_nbr z))
  let U := b_midU re me r m bright dim l.c l.H w.P
  let la := b_lam i.s e w.P v E k.t b
  let eta := j.s-b/2
  let h := b_turn la eta k.t w.P v E b
  let D := b_trend 0 la eta k.t (b_moveD r m h)
  let S := b_trend (b_cofDot r m bright dim) la eta k.t (b_moveS r m bright dim h)
  b_cheapest i j k p U && slopes D S l.c l.H b E v w

theorem firm_ok {e g : Box} {i j k : BLeg} {u : BTilt} {w : BEdge} {l : BLamp}
    {d a : BTriple} {e' g' : ℝ} {i' j' k' : Leg} {u' : Tilt} {w' : Edge} {l' : Lamp}
    (he : e.mem e') (hg : g.mem g') (hi : i.mem i') (hj : j.mem j') (hk : k.mem k')
    (hu : u.mem u') (hw : w.mem w') (hl : l.mem l') (hd : d.mem (groundR e' i' j' k'))
    (ha : a.mem (groundA e' w'.P i' j' k' (groundR e' i' j' k'))) {p : Bool}
    (rule : Rule e' i' j' k') (hend : 0 < endValue e' g' i' j' k' w' l' p)
    (ok : firm e g i j k u w l d a p = true) : Clear e' g' i' j' k' u' w' l' := by
  intro x b E v hx b0 b1 E0 E1 v0 v1 _
  unfold firm at ok
  obtain ⟨hcheap,hslopes⟩ := Bool.and_eq_true_iff.mp ok
  have hb := Box.zero_mem.between hw.B b0 b1
  have hE := Box.zero_mem.between hu.L E0 E1
  have hv := Box.zero_mem.between hw.P v0 v1
  have hy := b_change_mem hx hg hi hj hk
  have hz := b_endY_mem hi hj hk hg p
  have hbright := b_lights_mem hl.xyz
  have hdim := b_sparks_mem hl.xyz
  have hr := b_Triple_add_mem hd hy
  have hm := b_Triple_add_mem ha (b_Triple_half_mem (b_Triple_nbr_mem hy))
  have hre := b_Triple_add_mem hd hz
  have hme := b_Triple_add_mem ha (b_Triple_half_mem (b_Triple_nbr_mem hz))
  have hU := b_midU_mem hre hme hr hm hbright hdim hl.c hl.H hw.P
  have base := hinge rule hx hend (b_cheapest_ok hi hj hk hU hcheap)
  have hla := b_lam_mem hi.s he hw.P hv hE hk.t hb
  have heta := hj.s.sub (hb.div Box.two_mem)
  have hh := b_turn_mem hla heta hk.t hw.P hv hE hb
  have href := b_cofDot_mem hr hm hbright hdim
  rw [ref_eq] at href
  have hD := b_trend_mem Box.zero_mem hla heta hk.t (b_moveD_mem hr hm hh)
  have hS := b_trend_mem href hla heta hk.t (b_moveS_mem hr hm hbright hdim hh)
  exact slopes_ok hD hS hl.c hl.H hb hE hv hw b0 E0 base hslopes

end Boost.Chord.Mirror
