/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Secure

namespace Boost.Chord.Mirror

set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

theorem FitData.correct {p : Pad} {X Y : ℝ} (tile : Tile p X Y) {x y : Quad} {x' y' : ℝ}
    (hx : Quad.mem X Y x x') (hy : Quad.mem X Y y y') (t : FitData) :
    Quad.mem X Y (t.eval p x y) (t.actual x' y') := by
  have c := fun v => tile.quad (signedUnits_mem v)
  exact tile.qadd (tile.qadd (c t.base) (tile.qmul hx
    (tile.qadd (tile.qadd (c t.X) (tile.qmul (c t.XX) hx)) (tile.qmul (c t.XY) hy))))
    (tile.qmul hy (tile.qadd (c t.Y) (tile.qmul (c t.YY) hy)))

def QTicket.pieces (t : QTicket) (o : Origin) (c : Cell) : QProngs :=
  let pad := t.o.pad c
  let x := Quad.sub pad (t.o.xquad c) (.const (numbered o.a))
  let y := Quad.sub pad (t.o.yquad c) (.const (numbered o.b))
  ⟨t.g.eval pad x y,t.P.eval pad x y,t.Q.eval pad x y⟩

def examine (pad : Pad) (b : QPattern) (z : QProngs) (t : QTicket) : Bool :=
  let p := q_deploy pad b.e b.i b.j b.k z t.limits.quad
  let a := b.i.val
  let s := b.j.val
  let c := b.k.val
  b_live b.e.val.val a s c z.val p.val &&
    confirm pad (q_bonus pad b.e b.i b.j b.k p) &&
    secure pad b.e p.g b.k b.j b.i (first p.val) z.Q t.s0 false &&
    secure pad b.e p.g b.i b.j b.k (second p.val) z.P t.s2 false &&
    secure pad b.e p.g b.i b.k b.j (third p.val a s c) z.P t.s1 true &&
    secure pad b.e p.g b.k b.i b.j (fourth p.val a s c) z.Q t.s3 true

open Box in
theorem examine_ok {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y)
    {b : QPattern} {s : Pattern} {z : QProngs} {Z : Prongs}
    (hb : b.mem X Y s) (hz : z.mem X Y Z) (t : QTicket)
    (ok : examine pad b z t = true) : Reach s.e Z.g s.i s.j s.k := by
  simp only [examine, Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨⟨hf,hgap⟩,ha⟩,hc⟩,hd⟩,he⟩ := ok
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
  exact forge (z := Z) (u := lim) le_rfl
    (b_live_ok hb.e.val.val hb.i.val hb.j.val hb.k.val hz.val op hf)
    (confirm_ok tile (q_bonus_mem tile hb.e hb.i hb.j hb.k hp) hgap)
    (secure_ok tile hb.e hp.g hb.k hb.j hb.i f0 hz.Q t.s0 false ha)
    (secure_ok tile hb.e hp.g hb.i hb.j hb.k f2 hz.P t.s2 false hc)
    (secure_ok tile hb.e hp.g hb.i hb.k hb.j f1 hz.P t.s1 true hd)
    (secure_ok tile hb.e hp.g hb.k hb.i hb.j f3 hz.Q t.s3 true he)

def RangePaid (h : Rates) (o : Origin) (v : FitData) (c : Cell) :=
  ∀ x y : ℝ, c.holds x y →
    let b := measures h.a h.b h.c x y
    Reach b.e (v.actual (x-units o.a) (y-units o.b)) b.i b.j b.k

def rCheck (h : Rates) (o : Origin) (c : Cell) (t : QTicket) :=
  examine (t.o.pad c) (qChart h c t.o) (t.pieces o c) t

open Box in
theorem rLeaf {h : Rates} {c : Cell} {o : Origin} (t : QTicket) (ok : rCheck h o c t = true) :
    RangePaid h o t.g c := by
  intro x y hc
  obtain ⟨X,Y,tile,hx,hy⟩ := t.o.valid hc
  have cn := fun v => tile.quad (numeral v)
  have hb := q_measures_mem tile (cn h.a) (cn h.b) (cn h.c) hx hy
  have dx := tile.qsub hx (tile.quad (units_mem o.a))
  have dy := tile.qsub hy (tile.quad (units_mem o.b))
  have hz : QProngs.mem X Y (t.pieces o c)
      ⟨t.g.actual (x-units o.a) (y-units o.b),t.P.actual (x-units o.a) (y-units o.b),
        t.Q.actual (x-units o.a) (y-units o.b)⟩ :=
    ⟨FitData.correct tile dx dy t.g,FitData.correct tile dx dy t.P,FitData.correct tile dx dy t.Q⟩
  exact examine_ok tile hb hz t ok

theorem rSplitX {h : Rates} {o : Origin} {z : FitData} {l r u v : ℕ} (middle : ℕ)
    (left : RangePaid h o z ⟨l,middle,u,v⟩) (right : RangePaid h o z ⟨middle,r,u,v⟩) :
    RangePaid h o z ⟨l,r,u,v⟩ := by
  intro x y hx
  cases le_total x (coord middle) with
  | inl hl => exact left x y ⟨hx.1,hl,hx.2.2⟩
  | inr hr => exact right x y ⟨hr,hx.2⟩

theorem rSplitY {h : Rates} {o : Origin} {z : FitData} {l r u v : ℕ} (middle : ℕ)
    (left : RangePaid h o z ⟨l,r,u,middle⟩) (right : RangePaid h o z ⟨l,r,middle,v⟩) :
    RangePaid h o z ⟨l,r,u,v⟩ := by
  intro x y hx
  cases le_total y (coord middle) with
  | inl hl => exact left x y ⟨hx.1,hx.2.1,hx.2.2.1,hl⟩
  | inr hr => exact right x y ⟨hx.1,hx.2.1,hr,hx.2.2.2⟩

end Boost.Chord.Mirror
