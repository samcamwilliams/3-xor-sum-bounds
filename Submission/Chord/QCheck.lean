/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.QTerms

namespace Boost.Chord.Mirror

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

def confirm (pad : Pad) (a : Quad) : Bool :=
  a.test || (a.val.val.ok && (a.mid+pad.h*a.dx.val+pad.k*a.dy.val).pos)

theorem confirm_ok {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {a : Quad} {u : ℝ}
    (h : Quad.mem X Y a u) (ok : confirm pad a) : 0 < u := by
  rcases Bool.or_eq_true_iff.mp ok with ok | ok
  · exact h.positive ok
  obtain ⟨hv,hp⟩ := Bool.and_eq_true_iff.mp ok
  have hm : a.mid.ok = true := by
    change ((a.mid.ok && (pad.h.ok && a.dx.val.ok) && (pad.k.ok && a.dy.val.ok)) && _) = true at hp
    simp only [Bool.and_eq_true_iff] at hp
    exact hp.1.1.1
  obtain ⟨c,d,f,hc,hd,hf,rfl⟩ := h.grad hv hm
  exact ((hc.add (tile.dx.mul hd.val)).add (tile.dy.mul hf.val)).positive hp

def q_endY (pad : Pad) (i j k : QLeg) (g : Quad) (p : Bool) :=
  q_change pad i j k (if p then ⟨.const 0,.const 0,g⟩ else ⟨.const 0,g,.const 0⟩)

theorem q_endY_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y)
    {i j k : QLeg} {g : Quad} {i' j' k' : Leg} {g' : ℝ}
    (hi : i.mem X Y i') (hj : j.mem X Y j') (hk : k.mem X Y k') (hg : Quad.mem X Y g g') (p : Bool) :
    QTriple.mem X Y (q_endY pad i j k g p) (endY i' j' k' g' p) := by
  apply q_change_mem tile hi hj hk
  cases p
  · exact ⟨tile.quad Box.zero_mem,hg,tile.quad Box.zero_mem⟩
  · exact ⟨tile.quad Box.zero_mem,tile.quad Box.zero_mem,hg⟩

def charge (pad : Pad) (e g : Quad) (i j k : QLeg) (u : BTilt) (P : Quad) (s : Stamp) (p : Bool) :=
  let a := s.approx
  let l := a.beam
  let b := a.edge
  let t : BEdge := ⟨b.B,b.P,0,0,b.K⟩
  let w : BEdge := ⟨b.B,P.val.val,b.Y,b.Z,b.K⟩
  let d := q_groundR pad e i j k
  let h := q_groundA pad e P i j k d
  let z := q_endY pad i j k g p
  let fin := q_value pad (q_Triple_add pad d z) (q_Triple_add pad h (q_Triple_half pad (q_Triple_nbr pad z)))
    (b_lights l.xyz).quad (b_sparks l.xyz).quad l.c l.H P
  b_guard e.val.val i.val j.val k.val u t a.cap &&
    b_sufficient e.val.val i.val j.val k.val u w b.P && b_shines l &&
    firm e.val.val g.val.val i.val j.val k.val u w l d.val h.val p && confirm pad fin

theorem charge_ok {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y)
    {e g P : Quad} {i j k : QLeg} {u : BTilt}
    {e' g' P' : ℝ} {i' j' k' : Leg} {u' : Tilt}
    (he : Quad.mem X Y e e') (hg : Quad.mem X Y g g') (hi : QLeg.mem X Y i i')
    (hj : QLeg.mem X Y j j') (hk : QLeg.mem X Y k k') (hu : u.mem u') (hP : Quad.mem X Y P P')
    (s : Stamp) (p : Bool) (ok : charge pad e g i j k u P s p = true) :
    Opened e' g' i' j' k' u' P' := by
  simp only [charge, Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨ht,hs⟩,hl⟩,hf⟩,hv⟩ := ok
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
  refine firm_ok (p := p) he.val.val hg.val.val hi.val hj.val hk.val hu hw hbeam hd.val ha.val rule ?_ hf
  exact confirm_ok tile (q_value_mem tile (q_Triple_add_mem tile hd hz)
    (q_Triple_add_mem tile ha (q_Triple_half_mem tile (q_Triple_nbr_mem tile hz)))
    (BTriple.mem.quad tile (b_lights_mem hbeam.xyz)) (BTriple.mem.quad tile (b_sparks_mem hbeam.xyz))
    hbeam.c hbeam.H hP) hv

end Boost.Chord.Mirror
