/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Quantity

namespace Boost.Chord.Mirror

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure Ticket where
  g : ℕ
  h : ℕ
  da : ℕ
  db : ℕ
  dc : ℕ
  sec : ℕ
  M : ℕ
  L0 : ℕ
  L1 : ℕ
  L2 : ℕ
  s0 : Stamp
  s2 : Stamp
  s1 : Stamp
  s3 : Stamp
  deriving Repr

def Ticket.approx (t : Ticket) : BPlan :=
  ⟨numbered t.g,numbered t.h,numbered t.da,numbered t.db,numbered t.dc,numbered t.sec,
    numbered t.M,numbered t.L0,numbered t.L1,numbered t.L2⟩

noncomputable def Ticket.actual (t : Ticket) : Plan :=
  ⟨units t.g,units t.h,units t.da,units t.db,units t.dc,units t.sec,
    units t.M,units t.L0,units t.L1,units t.L2⟩

theorem Ticket.valid (t : Ticket) : t.approx.mem t.actual :=
  ⟨units_mem _,units_mem _,units_mem _,units_mem _,units_mem _,units_mem _,
    units_mem _,units_mem _,units_mem _,units_mem _⟩

def first (p : BPlan) : BTilt := ⟨p.da,0,0,0,p.L0,false⟩
def second (p : BPlan) : BTilt := ⟨p.dc,0,0,0,p.L2,false⟩
def third (p : BPlan) (i j k : BLeg) : BTilt := ⟨p.db,0,p.M,2*i.t*k.t*j.f/j.m,p.L1,true⟩
def fourth (p : BPlan) (i j k : BLeg) : BTilt := ⟨0,p.db,p.M,2*i.t*k.t*j.f/j.m,p.L1,true⟩

def audit (pad : Pad) (b : JPattern) (g : Box) (t : Ticket) :=
  let p := t.approx
  let a := b.i.val
  let s := b.j.val
  let c := b.k.val
  (p.g-g).nn && b_fit b.e.val a s c p &&
    watch pad b.e p.g b.k b.j b.i (first p) t.s0.approx &&
    watch pad b.e p.g b.i b.j b.k (second p) t.s2.approx &&
    watch pad b.e p.g b.i b.k b.j (third p a s c) t.s1.approx &&
    watch pad b.e p.g b.k b.i b.j (fourth p a s c) t.s3.approx

open Box in
theorem audit_ok {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y)
    {b : JPattern} {s : Pattern} {g : Box} {G : ℝ}
    (hb : b.mem X Y s) (hg : g.mem G) (t : Ticket) (ok : audit pad b g t = true) :
    Reach s.e G s.i s.j s.k := by
  simp only [audit, Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨⟨hg',hf⟩,ha⟩,hc⟩,hd⟩,he⟩ := ok
  have op := t.valid
  have refund := (((two_mem.mul hb.i.val.t).mul hb.k.val.t).mul hb.j.val.f).div hb.j.val.m
  have f0 : (first t.approx).mem (hit0 t.actual) :=
    ⟨op.da,zero_mem,zero_mem,zero_mem,op.L0,rfl⟩
  have f2 : (second t.approx).mem (hit2 t.actual) :=
    ⟨op.dc,zero_mem,zero_mem,zero_mem,op.L2,rfl⟩
  have f1 : (third t.approx b.i.val b.j.val b.k.val).mem (hit1 t.actual s.i s.j s.k) :=
    ⟨op.db,zero_mem,op.M,refund,op.L1,rfl⟩
  have f3 : (fourth t.approx b.i.val b.j.val b.k.val).mem (hit3 t.actual s.i s.j s.k) :=
    ⟨zero_mem,op.db,op.M,refund,op.L1,rfl⟩
  exact ⟨t.actual,hg.le op.g hg',b_fit_ok hb.e.val hb.i.val hb.j.val hb.k.val op hf,
    watch_ok tile hb.e op.g hb.k hb.j hb.i f0 t.s0 ha,
    watch_ok tile hb.e op.g hb.i hb.j hb.k f2 t.s2 hc,
    watch_ok tile hb.e op.g hb.i hb.k hb.j f1 t.s1 hd,
    watch_ok tile hb.e op.g hb.k hb.i hb.j f3 t.s3 he⟩

structure Cell where
  L : ℕ
  R : ℕ
  U : ℕ
  V : ℕ
  deriving Repr

noncomputable def coord (a : ℕ) : ℝ := a / 100000000

def atCoord (a : ℕ) : Box := point a / 100000000

theorem coord_mem (a : ℕ) : (atCoord a).mem (coord a) := by
  have coef : (100000000:Box).mem 100000000 := by
    change (point 100000000).mem _
    simpa using Box.numeral 100000000
  exact (Box.numeral a).div coef

def Cell.holds (c : Cell) (x y : ℝ) :=
  coord c.L ≤ x ∧ x ≤ coord c.R ∧ coord c.U ≤ y ∧ y ≤ coord c.V

def Cell.hor (c : Cell) := hull (atCoord c.L) (atCoord c.R)
def Cell.vert (c : Cell) := hull (atCoord c.U) (atCoord c.V)
def Cell.ctrX (c : Cell) := (atCoord c.L+atCoord c.R)/2
def Cell.ctrY (c : Cell) := (atCoord c.U+atCoord c.V)/2
def Cell.pad (c : Cell) : Pad := ⟨c.hor-c.ctrX,c.vert-c.ctrY⟩
def Cell.xjet (c : Cell) : Jet := ⟨c.ctrX,1,0,c.hor⟩
def Cell.yjet (c : Cell) : Jet := ⟨c.ctrY,0,1,c.vert⟩

def chart (h : Rates) (c : Cell) :=
  j_measures c.pad (Jet.const (point h.a)) (Jet.const (point h.b)) (Jet.const (point h.c))
    c.xjet c.yjet

def need (h : Rates) (eps : ℕ) (b : JPattern) :=
  b_slack (point h.l) (point h.m) (point h.u) (point h.v) (point h.w) (point h.K)
    (point eps) b.i.val b.j.val b.k.val

def approve (h : Rates) (eps : ℕ) (c : Cell) (t : Ticket) :=
  let b := chart h c
  audit c.pad b (need h eps b) t

open Box in
theorem approve_ok {h : Rates} {eps : ℕ} {c : Cell} (t : Ticket) (ok : approve h eps c t = true)
    {x y : ℝ} (hc : c.holds x y) : localize h x y eps := by
  let X := x-(coord c.L+coord c.R)/2
  let Y := y-(coord c.U+coord c.V)/2
  have hx := (coord_mem c.L).between (coord_mem c.R) hc.1 hc.2.1
  have hy := (coord_mem c.U).between (coord_mem c.V) hc.2.2.1 hc.2.2.2
  have hcx := ((coord_mem c.L).add (coord_mem c.R)).div two_mem
  have hcy := ((coord_mem c.U).add (coord_mem c.V)).div two_mem
  have tile : Tile c.pad X Y := ⟨hx.sub hcx,hy.sub hcy⟩
  have xx : Jet.mem X Y c.xjet x := ⟨hx,fun _ => ⟨_,_,_,hcx,one_mem,zero_mem,by unfold X; ring⟩⟩
  have yy : Jet.mem X Y c.yjet y := ⟨hy,fun _ => ⟨_,_,_,hcy,zero_mem,one_mem,by unfold Y; ring⟩⟩
  have hb := j_measures_mem tile (tile.const (numeral h.a)) (tile.const (numeral h.b))
    (tile.const (numeral h.c)) xx yy
  have hs := b_slack_mem (numeral h.l) (numeral h.m) (numeral h.u) (numeral h.v)
    (numeral h.w) (numeral h.K) (numeral eps) hb.i.val hb.j.val hb.k.val
  exact audit_ok tile hb hs t ok

end Boost.Chord.Mirror
