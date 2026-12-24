/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.QCheck
import Submission.Chord.Rings

namespace Boost.Chord.Mirror

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

structure FitData where
  base : ℤ
  X : ℤ
  Y : ℤ
  XX : ℤ
  XY : ℤ
  YY : ℤ
  deriving Repr

def FitData.eval (t : FitData) (p : Pad) (x y : Quad) : Quad :=
  let c := fun v => Quad.const (signedNumbered v)
  let a := Quad.add p
  let m := Quad.mul p
  a (a (c t.base) (m x (a (a (c t.X) (m (c t.XX) x)) (m (c t.XY) y))))
    (m y (a (c t.Y) (m (c t.YY) y)))

theorem FitData.valid {p : Pad} {X Y : ℝ} (tile : Tile p X Y) {x y : Quad} {x' y' : ℝ}
    (hx : Quad.mem X Y x x') (hy : Quad.mem X Y y y') (t : FitData) :
    ∃ u, Quad.mem X Y (t.eval p x y) u := by
  have c := fun v => tile.quad (signedUnits_mem v)
  exact ⟨_,tile.qadd (tile.qadd (c t.base) (tile.qmul hx
    (tile.qadd (tile.qadd (c t.X) (tile.qmul (c t.XX) hx)) (tile.qmul (c t.XY) hy))))
    (tile.qmul hy (tile.qadd (c t.Y) (tile.qmul (c t.YY) hy)))⟩

structure QTicket where
  o : Origin
  g : FitData
  P : FitData
  Q : FitData
  L0 : ℕ
  L1 : ℕ
  L2 : ℕ
  s0 : Stamp
  s2 : Stamp
  s1 : Stamp
  s3 : Stamp
  deriving Repr

def QTicket.prongs (t : QTicket) (c : Cell) : QProngs :=
  let pad := t.o.pad c
  let x := Quad.sub pad (t.o.xquad c) (.const (numbered t.o.a))
  let y := Quad.sub pad (t.o.yquad c) (.const (numbered t.o.b))
  ⟨t.g.eval pad x y,t.P.eval pad x y,t.Q.eval pad x y⟩

def QTicket.limits (t : QTicket) : BTriple := ⟨numbered t.L0,numbered t.L1,numbered t.L2⟩

def scrutinize (pad : Pad) (b : QPattern) (g : Quad) (z : QProngs) (t : QTicket) : Bool :=
  let p := q_deploy pad b.e b.i b.j b.k z t.limits.quad
  let a := b.i.val
  let s := b.j.val
  let c := b.k.val
  confirm pad (Quad.sub pad z.g g) && b_live b.e.val.val a s c z.val p.val &&
    confirm pad (q_bonus pad b.e b.i b.j b.k p) &&
    charge pad b.e p.g b.k b.j b.i (first p.val) z.Q t.s0 false &&
    charge pad b.e p.g b.i b.j b.k (second p.val) z.P t.s2 false &&
    charge pad b.e p.g b.i b.k b.j (third p.val a s c) z.P t.s1 true &&
    charge pad b.e p.g b.k b.i b.j (fourth p.val a s c) z.Q t.s3 true

open Box in
theorem scrutinize_ok {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y)
    {b : QPattern} {s : Pattern} {g : Quad} {G : ℝ} {z : QProngs} {Z : Prongs}
    (hb : b.mem X Y s) (hg : Quad.mem X Y g G) (hz : z.mem X Y Z) (t : QTicket)
    (ok : scrutinize pad b g z t = true) : Reach s.e G s.i s.j s.k := by
  simp only [scrutinize, Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨hg',hf⟩,hgap⟩,ha⟩,hc⟩,hd⟩,he⟩ := ok
  let lim : Triple := ⟨units t.L0,units t.L1,units t.L2⟩
  have hl : t.limits.mem lim := ⟨units_mem _,units_mem _,units_mem _⟩
  let p := q_deploy pad b.e b.i b.j b.k z t.limits.quad
  let plan := deploy s.e s.i s.j s.k Z lim
  have hp : QPlan.mem X Y p plan := q_deploy_mem tile hb.e hb.i hb.j hb.k hz (BTriple.mem.quad tile hl)
  have op := hp.val
  have refund := (((two_mem.mul hb.i.val.t).mul hb.k.val.t).mul hb.j.val.f).div hb.j.val.m
  have f0 : (first p.val).mem (hit0 plan) :=
    ⟨op.da,zero_mem,zero_mem,zero_mem,op.L0,rfl⟩
  have f2 : (second p.val).mem (hit2 plan) :=
    ⟨op.dc,zero_mem,zero_mem,zero_mem,op.L2,rfl⟩
  have f1 : (third p.val b.i.val b.j.val b.k.val).mem (hit1 plan s.i s.j s.k) :=
    ⟨op.db,zero_mem,op.M,refund,op.L1,rfl⟩
  have f3 : (fourth p.val b.i.val b.j.val b.k.val).mem (hit3 plan s.i s.j s.k) :=
    ⟨zero_mem,op.db,op.M,refund,op.L1,rfl⟩
  exact forge (z := Z) (u := lim) (sub_pos.mp (confirm_ok tile (tile.qsub hz.g hg) hg')).le
    (b_live_ok hb.e.val.val hb.i.val hb.j.val hb.k.val hz.val op hf)
    (confirm_ok tile (q_bonus_mem tile hb.e hb.i hb.j hb.k hp) hgap)
    (charge_ok tile hb.e hp.g hb.k hb.j hb.i f0 hz.Q t.s0 false ha)
    (charge_ok tile hb.e hp.g hb.i hb.j hb.k f2 hz.P t.s2 false hc)
    (charge_ok tile hb.e hp.g hb.i hb.k hb.j f1 hz.P t.s1 true hd)
    (charge_ok tile hb.e hp.g hb.k hb.i hb.j f3 hz.Q t.s3 true he)

def qChart (h : Rates) (c : Cell) (o : Origin) :=
  q_measures (o.pad c) (.const (point h.a)) (.const (point h.b)) (.const (point h.c))
    (o.xquad c) (o.yquad c)

def qNeed (pad : Pad) (h : Rates) (b : QPattern) :=
  q_savedBy pad (.const (point h.l)) (.const (point h.m)) (.const (point h.u))
    (.const (point h.v)) (.const (point h.w)) (.const (point h.K)) b

def qApprove (h : Rates) (c : Cell) (t : QTicket) :=
  let b := qChart h c t.o
  scrutinize (t.o.pad c) b (qNeed (t.o.pad c) h b) (t.prongs c) t

open Box in
theorem qLeaf {h : Rates} {c : Cell} (t : QTicket) (ok : qApprove h c t = true) : Paid h c := by
  intro x y z _ _ _ hc
  right
  obtain ⟨X,Y,tile,hx,hy⟩ := t.o.valid hc
  have cn := fun v => tile.quad (numeral v)
  have hb := q_measures_mem tile (cn h.a) (cn h.b) (cn h.c) hx hy
  have hs := q_savedBy_mem tile (cn h.l) (cn h.m) (cn h.u) (cn h.v) (cn h.w) (cn h.K) hb
  have dx := tile.qsub hx (tile.quad (units_mem t.o.a))
  have dy := tile.qsub hy (tile.quad (units_mem t.o.b))
  obtain ⟨g,hg⟩ := FitData.valid tile dx dy t.g
  obtain ⟨P,hP⟩ := FitData.valid tile dx dy t.P
  obtain ⟨Q,hQ⟩ := FitData.valid tile dx dy t.Q
  have hz : QProngs.mem X Y (t.prongs c) ⟨g,P,Q⟩ := ⟨hg,hP,hQ⟩
  exact scrutinize_ok tile hb hs hz t ok

end Boost.Chord.Mirror
