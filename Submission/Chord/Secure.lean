/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Verify

namespace Boost.Chord.Mirror

set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def market (pad : Pad) (g : Box) (i j k : QLeg) (P : Quad) (l : BLamp) (d a z : JTriple) (p : Bool) :=
  let y := (b_change g i.val j.val k.val).jet
  let r := j_Triple_add pad d y
  let m := j_Triple_add pad a (j_Triple_half pad (j_Triple_nbr pad y))
  let re := j_Triple_add pad d z
  let me := j_Triple_add pad a (j_Triple_half pad (j_Triple_nbr pad z))
  let U := j_midU pad re me r m (b_lights l.xyz).jet (b_sparks l.xyz).jet (.const l.c) (.const l.H) P.val
  priceOK p (j_costs pad (wide i) (wide j) (wide k) U).val

theorem market_ok {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y)
    {g : Box} {i j k : QLeg} {P : Quad} {l : BLamp} {d a z : JTriple}
    {e' g' : ℝ} {i' j' k' : Leg} {w' : Edge} {l' : Lamp} {p : Bool}
    (hg : g.mem g') (hi : i.mem X Y i') (hj : j.mem X Y j') (hk : k.mem X Y k')
    (hP : Quad.mem X Y P w'.P) (hl : l.mem l') (hd : d.mem X Y (groundR e' i' j' k'))
    (ha : a.mem X Y (groundA e' w'.P i' j' k' (groundR e' i' j' k')))
    (hz : z.mem X Y (endY i' j' k' g' p)) (ok : market pad g i j k P l d a z p = true) :
    ∀ x, Sane g' x → cheapest i' j' k' p (hingeU e' g' i' j' k' w' l' p x) := by
  intro x hx
  have hy := BTriple.mem.jet tile (b_change_mem hx hg hi.val hj.val hk.val)
  have hbright := BTriple.mem.jet tile (b_lights_mem hl.xyz)
  have hdim := BTriple.mem.jet tile (b_sparks_mem hl.xyz)
  have hr := j_Triple_add_mem tile hd hy
  have hm := j_Triple_add_mem tile ha (j_Triple_half_mem tile (j_Triple_nbr_mem tile hy))
  have hre := j_Triple_add_mem tile hd hz
  have hme := j_Triple_add_mem tile ha (j_Triple_half_mem tile (j_Triple_nbr_mem tile hz))
  have hU := j_midU_mem tile hre hme hr hm hbright hdim (tile.const hl.c) (tile.const hl.H) hP.val
  exact priceOK_ok (j_costs_mem tile (wide_mem hi) (wide_mem hj) (wide_mem hk) hU).val ok

def secure (pad : Pad) (e g : Quad) (i j k : QLeg) (u : BTilt) (P : Quad) (s : Stamp) (p : Bool) :=
  let a := s.approx
  let l := a.beam
  let b := a.edge
  let t : BEdge := ⟨b.B,b.P,0,0,b.K⟩
  let w : BEdge := ⟨b.B,P.val.val,b.Y,b.Z,b.K⟩
  let d := q_groundR pad e i j k
  let h := q_groundA pad e P i j k d
  let z := q_endY pad i j k g p
  let fin := q_newVal pad (q_altD pad e P i j k d h z) (q_Triple_add pad d z) (q_Triple_add pad h (q_Triple_half pad (q_Triple_nbr pad z)))
    (b_lights l.xyz).quad (b_sparks l.xyz).quad l.c l.H P
  b_guard e.val.val i.val j.val k.val u t a.cap &&
    b_sufficient e.val.val i.val j.val k.val u w b.P && b_shines l &&
    verify e.val.val g.val.val i.val j.val k.val u w l (slim pad d).val (slim pad h).val &&
    market pad g.val.val i j k P l (slim pad d) (slim pad h) (slim pad z) p && confirm pad fin

theorem secure_ok {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y)
    {e g P : Quad} {i j k : QLeg} {u : BTilt}
    {e' g' P' : ℝ} {i' j' k' : Leg} {u' : Tilt}
    (he : Quad.mem X Y e e') (hg : Quad.mem X Y g g') (hi : QLeg.mem X Y i i')
    (hj : QLeg.mem X Y j j') (hk : QLeg.mem X Y k k') (hu : u.mem u') (hP : Quad.mem X Y P P')
    (s : Stamp) (p : Bool) (ok : secure pad e g i j k u P s p = true) :
    Opened e' g' i' j' k' u' P' := by
  simp only [secure, Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨⟨ht,hs⟩,hl⟩,hf⟩,hm⟩,hv⟩ := ok
  let w : Edge := ⟨units s.B,P',units s.Y,units s.Z,units s.K⟩
  let b := s.approx.edge
  have hw : BEdge.mem ⟨b.B,P.val.val,b.Y,b.Z,b.K⟩ w :=
    ⟨units_mem _,hP.val.val,units_mem _,units_mem _,units_mem _⟩
  have htop : BEdge.mem ⟨b.B,b.P,0,0,b.K⟩ ⟨w.B,units s.P,0,0,w.K⟩ :=
    ⟨units_mem _,units_mem _,Box.zero_mem,Box.zero_mem,units_mem _⟩
  have hbeam : s.approx.beam.mem ⟨⟨units s.x,units s.y,units s.z⟩,units s.c,units s.H⟩ :=
    ⟨⟨units_mem _,units_mem _,units_mem _⟩,units_mem _,units_mem _⟩
  refine openCase (w := w) (b_guard_ok he.val.val hi.val hj.val hk.val hu htop (units_mem s.C) ht)
    (b_sufficient_ok he.val.val hi.val hj.val hk.val hu hw (units_mem s.P) hs)
    (b_shines_ok hbeam hl) (fun rule => ?_)
  have hd := q_groundR_mem tile he hi hj hk
  have ha := q_groundA_mem tile he hP hi hj hk hd
  have hz := q_endY_mem tile hi hj hk hg p
  refine verify_ok (p := p) he.val.val hg.val.val hi.val hj.val hk.val hu hw hbeam
    (slim_mem tile hd).val (slim_mem tile ha).val rule ?_
    (market_ok (w' := w) tile hg.val.val hi hj hk hP hbeam (slim_mem tile hd)
      (slim_mem tile ha) (slim_mem tile hz) hm) hf
  have hval := confirm_ok tile (q_newVal_mem tile (q_altD_mem tile he hP hi hj hk hd ha hz)
    (q_Triple_add_mem tile hd hz)
    (q_Triple_add_mem tile ha (q_Triple_half_mem tile (q_Triple_nbr_mem tile hz)))
    (BTriple.mem.quad tile (b_lights_mem hbeam.xyz)) (BTriple.mem.quad tile (b_sparks_mem hbeam.xyz))
    hbeam.c hbeam.H hP) hv
  rw [altD_eq rule] at hval
  exact hval

end Boost.Chord.Mirror
