/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Trial

namespace Boost.Chord.Mirror

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

def scan (pad : Pad) (e : Jet) (g : Box) (i j k : JLeg) (u : BTilt) (w : BEdge) (l : BLamp) : Bool :=
  let b := hull 0 w.B
  let E := hull 0 u.L
  let v := hull 0 w.P
  let y := b_change g i.val j.val k.val
  let d := j_groundR pad e i j k
  let a := j_groundA pad e (Jet.const w.P) i j k d
  let bright := b_lights l.xyz
  let dim := b_sparks l.xyz
  let shift := b_Triple_half (b_Triple_nbr y)
  let f := b_Triple_add d.val (b_Triple_half y)
  let q := b_Triple_add a.val (b_Triple_half shift)
  let r := b_Triple_add d.val y
  let m := b_Triple_add a.val shift
  let la := b_lam i.val.s e.val w.P v E k.val.t b
  let eta := j.val.s-b/2
  let h := b_turn la eta k.val.t w.P v E b
  let D0 := (j_baseD pad e (Jet.const w.P) i j k d a).val
  let S0 := (j_cofDot pad d a bright.jet dim.jet).val
  let D1 := payment (b_gradD f q) g i.val j.val k.val
  let S1 := payment (b_gradS f q bright dim) g i.val j.val k.val
  let D := b_trend (D0+D1) la eta k.val.t (b_moveD r m h)
  let S := b_trend (S0+S1) la eta k.val.t (b_moveS r m bright dim h)
  b_screen D S l.c l.H b E v w

theorem scan_ok {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y)
    {e : Jet} {g : Box} {i j k : JLeg} {u : BTilt} {w : BEdge} {l : BLamp}
    {e' g' : ℝ} {i' j' k' : Leg} {u' : Tilt} {w' : Edge} {l' : Lamp}
    (he : Jet.mem X Y e e') (hg : g.mem g') (hi : JLeg.mem X Y i i') (hj : JLeg.mem X Y j j')
    (hk : JLeg.mem X Y k k') (hu : u.mem u') (hw : w.mem w') (hl : l.mem l')
    (ok : scan pad e g i j k u w l = true) : Clear e' g' i' j' k' u' w' l' := by
  intro x b E v hx b0 b1 E0 E1 v0 v1 _
  have hb := Box.zero_mem.between hw.B b0 b1
  have hE := Box.zero_mem.between hu.L E0 E1
  have hv := Box.zero_mem.between hw.P v0 v1
  have hy := b_change_mem hx hg hi.val hj.val hk.val
  have hd := j_groundR_mem tile he hi hj hk
  have ha := j_groundA_mem tile he (tile.const hw.P) hi hj hk hd
  have hu' := b_lights_mem hl.xyz
  have ho' := b_sparks_mem hl.xyz
  have hs := b_Triple_half_mem (b_Triple_nbr_mem hy)
  have hf := b_Triple_add_mem hd.val (b_Triple_half_mem hy)
  have hq := b_Triple_add_mem ha.val (b_Triple_half_mem hs)
  have hr := b_Triple_add_mem hd.val hy
  have hm := b_Triple_add_mem ha.val hs
  have hla := b_lam_mem hi.val.s he.val hw.P hv hE hk.val.t hb
  have heta := hj.val.s.sub (hb.div Box.two_mem)
  have hh := b_turn_mem hla heta hk.val.t hw.P hv hE hb
  have D0 := (j_baseD_mem tile he (tile.const hw.P) hi hj hk hd ha).val
  have S0 := (j_cofDot_mem tile hd ha (BTriple.mem.jet tile hu') (BTriple.mem.jet tile ho')).val
  have D1 := payment_mem (b_gradD_mem hf hq) hx hg hi.val hj.val hk.val
  have S1 := payment_mem (b_gradS_mem hf hq hu' ho') hx hg hi.val hj.val hk.val
  have D := b_trend_mem (D0.add D1) hla heta hk.val.t (b_moveD_mem hr hm hh)
  have S := b_trend_mem (S0.add S1) hla heta hk.val.t (b_moveS_mem hr hm hu' ho' hh)
  exact b_screen_ok D S hl.c hl.H hb hE hv hw ok

structure Watch where
  edge : BEdge
  cap : Box
  beam : BLamp

def watch (pad : Pad) (e : Jet) (g : Box) (i j k : JLeg) (u : BTilt) (d : Watch) :=
  b_guard e.val i.val j.val k.val u d.edge d.cap && b_shines d.beam &&
    scan pad e g i j k u d.edge d.beam

noncomputable def BoxValue (a : Box) : ℝ := a.l / (scale:ℝ)

theorem any_value (a : Box) (ha : a.l ≤ a.r) : a.mem (BoxValue a) := by
  intro _
  rw [BoxValue,div_mul_cancel₀ _ (Int.cast_ne_zero.mpr (by decide : scale ≠ 0))]
  exact ⟨le_rfl,Int.cast_le.mpr ha⟩

def numbered (n : ℕ) : Box := ⟨n,n,true⟩
noncomputable def units (n : ℕ) : ℝ := BoxValue (numbered n)
theorem units_mem (n : ℕ) : (numbered n).mem (units n) := any_value _ le_rfl

structure Stamp where
  B : ℕ
  P : ℕ
  Y : ℕ
  Z : ℕ
  K : ℕ
  C : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  c : ℕ
  H : ℕ
  deriving Repr

def Stamp.approx (s : Stamp) : Watch :=
  ⟨⟨numbered s.B,numbered s.P,numbered s.Y,numbered s.Z,numbered s.K⟩,numbered s.C,
    ⟨⟨numbered s.x,numbered s.y,numbered s.z⟩,numbered s.c,numbered s.H⟩⟩

theorem watch_ok {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y)
    {e : Jet} {g : Box} {i j k : JLeg} {u : BTilt}
    {e' g' : ℝ} {i' j' k' : Leg} {u' : Tilt}
    (he : Jet.mem X Y e e') (hg : g.mem g') (hi : JLeg.mem X Y i i') (hj : JLeg.mem X Y j j')
    (hk : JLeg.mem X Y k k') (hu : u.mem u') (s : Stamp)
    (ok : watch pad e g i j k u s.approx = true) : Defense e' g' i' j' k' u' := by
  simp only [watch, Bool.and_eq_true_iff] at ok
  have hw : s.approx.edge.mem ⟨units s.B,units s.P,units s.Y,units s.Z,units s.K⟩ :=
    ⟨units_mem _,units_mem _,units_mem _,units_mem _,units_mem _⟩
  have hl : s.approx.beam.mem ⟨⟨units s.x,units s.y,units s.z⟩,units s.c,units s.H⟩ :=
    ⟨⟨units_mem _,units_mem _,units_mem _⟩,units_mem _,units_mem _⟩
  exact ⟨_,_,_,.inl (b_guard_ok he.val hi.val hj.val hk.val hu hw (units_mem s.C) ok.1.1),
    b_shines_ok hl ok.1.2,fun _ => scan_ok tile he hg hi hj hk hu hw hl ok.2⟩

end Boost.Chord.Mirror
