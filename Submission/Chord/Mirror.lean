/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Jet
import Submission.Chord.Defend

namespace Boost.Chord
namespace Mirror

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem neg_mem {q : Box} {r : ℝ} (h : q.mem r) : (0-q).mem (-r) := by
  simpa using Box.zero_mem.sub h

structure BLeg where
  s : Box
  t : Box
  m : Box
  f : Box

structure BLeg.mem (d : BLeg) (a : Leg) : Prop where
  s : Box.mem d.s a.s
  t : Box.mem d.t a.t
  m : Box.mem d.m a.m
  f : Box.mem d.f a.f

structure JLeg where
  s : Jet
  t : Jet
  m : Jet
  f : Jet

structure JLeg.mem (X Y : ℝ) (d : JLeg) (a : Leg) : Prop where
  s : Jet.mem X Y d.s a.s
  t : Jet.mem X Y d.t a.t
  m : Jet.mem X Y d.m a.m
  f : Jet.mem X Y d.f a.f

def JLeg.val (d : JLeg) : BLeg := ⟨d.s.val,d.t.val,d.m.val,d.f.val⟩

theorem JLeg.mem.val {X Y : ℝ} {d : JLeg} {a : Leg} (h : JLeg.mem X Y d a) :
    BLeg.mem d.val a := ⟨h.s.val,h.t.val,h.m.val,h.f.val⟩

def BLeg.jet (d : BLeg) : JLeg := ⟨Jet.const d.s,Jet.const d.t,Jet.const d.m,Jet.const d.f⟩

theorem BLeg.mem.jet {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {d : BLeg} {a : Leg} (h : BLeg.mem d a) :
    JLeg.mem X Y d.jet a := ⟨tile.const h.s,tile.const h.t,tile.const h.m,tile.const h.f⟩

structure BTriple where
  x : Box
  y : Box
  z : Box

structure BTriple.mem (d : BTriple) (a : Triple) : Prop where
  x : Box.mem d.x a.x
  y : Box.mem d.y a.y
  z : Box.mem d.z a.z

structure JTriple where
  x : Jet
  y : Jet
  z : Jet

structure JTriple.mem (X Y : ℝ) (d : JTriple) (a : Triple) : Prop where
  x : Jet.mem X Y d.x a.x
  y : Jet.mem X Y d.y a.y
  z : Jet.mem X Y d.z a.z

def JTriple.val (d : JTriple) : BTriple := ⟨d.x.val,d.y.val,d.z.val⟩

theorem JTriple.mem.val {X Y : ℝ} {d : JTriple} {a : Triple} (h : JTriple.mem X Y d a) :
    BTriple.mem d.val a := ⟨h.x.val,h.y.val,h.z.val⟩

def BTriple.jet (d : BTriple) : JTriple := ⟨Jet.const d.x,Jet.const d.y,Jet.const d.z⟩

theorem BTriple.mem.jet {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {d : BTriple} {a : Triple} (h : BTriple.mem d a) :
    JTriple.mem X Y d.jet a := ⟨tile.const h.x,tile.const h.y,tile.const h.z⟩

structure BTrend where
  ref : Box
  dv : Box
  de : Box
  db : Box

structure BTrend.mem (d : BTrend) (a : Trend) : Prop where
  ref : Box.mem d.ref a.ref
  dv : Box.mem d.dv a.dv
  de : Box.mem d.de a.de
  db : Box.mem d.db a.db

structure BTilt where
  left : Box
  right : Box
  M : Box
  R : Box
  L : Box
  ordered : Bool

structure BTilt.mem (d : BTilt) (a : Tilt) : Prop where
  left : Box.mem d.left a.left
  right : Box.mem d.right a.right
  M : Box.mem d.M a.M
  R : Box.mem d.R a.R
  L : Box.mem d.L a.L
  ordered : d.ordered = a.ordered

structure BEdge where
  B : Box
  P : Box
  Y : Box
  Z : Box
  K : Box

structure BEdge.mem (d : BEdge) (a : Edge) : Prop where
  B : Box.mem d.B a.B
  P : Box.mem d.P a.P
  Y : Box.mem d.Y a.Y
  Z : Box.mem d.Z a.Z
  K : Box.mem d.K a.K

structure BPlan where
  g : Box
  h : Box
  da : Box
  db : Box
  dc : Box
  sec : Box
  M : Box
  L0 : Box
  L1 : Box
  L2 : Box

structure BPlan.mem (d : BPlan) (a : Plan) : Prop where
  g : Box.mem d.g a.g
  h : Box.mem d.h a.h
  da : Box.mem d.da a.da
  db : Box.mem d.db a.db
  dc : Box.mem d.dc a.dc
  sec : Box.mem d.sec a.sec
  M : Box.mem d.M a.M
  L0 : Box.mem d.L0 a.L0
  L1 : Box.mem d.L1 a.L1
  L2 : Box.mem d.L2 a.L2

structure BLamp where
  xyz : BTriple
  c : Box
  H : Box

structure BLamp.mem (d : BLamp) (a : Lamp) : Prop where
  xyz : BTriple.mem d.xyz a.xyz
  c : Box.mem d.c a.c
  H : Box.mem d.H a.H

def b_Triple_sum (u : BTriple) : Box :=
  ((u.x+u.y)+u.z)

theorem b_Triple_sum_mem {u : BTriple} {_u : Triple}
    (ok_u : BTriple.mem u _u) :
    Box.mem (b_Triple_sum u) (Triple.sum _u) := by
  exact (Box.mem.add (Box.mem.add ok_u.x ok_u.y) ok_u.z)

def b_Triple_dot (u : BTriple) (v : BTriple) : Box :=
  (((u.x*v.x)+(u.y*v.y))+(u.z*v.z))

theorem b_Triple_dot_mem {u : BTriple} {_u : Triple} {v : BTriple} {_v : Triple}
    (ok_u : BTriple.mem u _u)
    (ok_v : BTriple.mem v _v) :
    Box.mem (b_Triple_dot u v) (Triple.dot _u _v) := by
  exact (Box.mem.add (Box.mem.add (Box.mem.mul ok_u.x ok_v.x) (Box.mem.mul ok_u.y ok_v.y)) (Box.mem.mul ok_u.z ok_v.z))

def b_Triple_add (u : BTriple) (v : BTriple) : BTriple :=
  ⟨(u.x+v.x),(u.y+v.y),(u.z+v.z)⟩

theorem b_Triple_add_mem {u : BTriple} {_u : Triple} {v : BTriple} {_v : Triple}
    (ok_u : BTriple.mem u _u)
    (ok_v : BTriple.mem v _v) :
    BTriple.mem (b_Triple_add u v) (Triple.add _u _v) := by
  exact ⟨(Box.mem.add ok_u.x ok_v.x),(Box.mem.add ok_u.y ok_v.y),(Box.mem.add ok_u.z ok_v.z)⟩

def b_Triple_sub (u : BTriple) (v : BTriple) : BTriple :=
  ⟨(u.x-v.x),(u.y-v.y),(u.z-v.z)⟩

theorem b_Triple_sub_mem {u : BTriple} {_u : Triple} {v : BTriple} {_v : Triple}
    (ok_u : BTriple.mem u _u)
    (ok_v : BTriple.mem v _v) :
    BTriple.mem (b_Triple_sub u v) (Triple.sub _u _v) := by
  exact ⟨(Box.mem.sub ok_u.x ok_v.x),(Box.mem.sub ok_u.y ok_v.y),(Box.mem.sub ok_u.z ok_v.z)⟩

def b_Triple_half (u : BTriple) : BTriple :=
  ⟨(u.x/2),(u.y/2),(u.z/2)⟩

theorem b_Triple_half_mem {u : BTriple} {_u : Triple}
    (ok_u : BTriple.mem u _u) :
    BTriple.mem (b_Triple_half u) (Triple.half _u) := by
  exact ⟨(Box.mem.div ok_u.x Box.two_mem),(Box.mem.div ok_u.y Box.two_mem),(Box.mem.div ok_u.z Box.two_mem)⟩

def b_Triple_nbr (u : BTriple) : BTriple :=
  ⟨(u.y+u.z),(u.z+u.x),(u.x+u.y)⟩

theorem b_Triple_nbr_mem {u : BTriple} {_u : Triple}
    (ok_u : BTriple.mem u _u) :
    BTriple.mem (b_Triple_nbr u) (Triple.nbr _u) := by
  exact ⟨(Box.mem.add ok_u.y ok_u.z),(Box.mem.add ok_u.z ok_u.x),(Box.mem.add ok_u.x ok_u.y)⟩

def b_Triple_cross (u : BTriple) : BTriple :=
  ⟨(u.y*u.z),(u.z*u.x),(u.x*u.y)⟩

theorem b_Triple_cross_mem {u : BTriple} {_u : Triple}
    (ok_u : BTriple.mem u _u) :
    BTriple.mem (b_Triple_cross u) (Triple.cross _u) := by
  exact ⟨(Box.mem.mul ok_u.y ok_u.z),(Box.mem.mul ok_u.z ok_u.x),(Box.mem.mul ok_u.x ok_u.y)⟩

def b_Triple_hadamard (u : BTriple) (v : BTriple) : BTriple :=
  ⟨(u.x*v.x),(u.y*v.y),(u.z*v.z)⟩

theorem b_Triple_hadamard_mem {u : BTriple} {_u : Triple} {v : BTriple} {_v : Triple}
    (ok_u : BTriple.mem u _u)
    (ok_v : BTriple.mem v _v) :
    BTriple.mem (b_Triple_hadamard u v) (Triple.hadamard _u _v) := by
  exact ⟨(Box.mem.mul ok_u.x ok_v.x),(Box.mem.mul ok_u.y ok_v.y),(Box.mem.mul ok_u.z ok_v.z)⟩

def b_Triple_polar (u : BTriple) (v : BTriple) : BTriple :=
  ⟨((u.y*v.z)+(u.z*v.y)),((u.z*v.x)+(u.x*v.z)),((u.x*v.y)+(u.y*v.x))⟩

theorem b_Triple_polar_mem {u : BTriple} {_u : Triple} {v : BTriple} {_v : Triple}
    (ok_u : BTriple.mem u _u)
    (ok_v : BTriple.mem v _v) :
    BTriple.mem (b_Triple_polar u v) (Triple.polar _u _v) := by
  exact ⟨(Box.mem.add (Box.mem.mul ok_u.y ok_v.z) (Box.mem.mul ok_u.z ok_v.y)),(Box.mem.add (Box.mem.mul ok_u.z ok_v.x) (Box.mem.mul ok_u.x ok_v.z)),(Box.mem.add (Box.mem.mul ok_u.x ok_v.y) (Box.mem.mul ok_u.y ok_v.x))⟩

def b_Triple_twice (u : BTriple) : BTriple :=
  ⟨(2*u.x),(2*u.y),(2*u.z)⟩

theorem b_Triple_twice_mem {u : BTriple} {_u : Triple}
    (ok_u : BTriple.mem u _u) :
    BTriple.mem (b_Triple_twice u) (Triple.twice _u) := by
  exact ⟨(Box.mem.mul Box.two_mem ok_u.x),(Box.mem.mul Box.two_mem ok_u.y),(Box.mem.mul Box.two_mem ok_u.z)⟩

def b_Triple_third (u : BTriple) : BTriple :=
  ⟨(u.x/3),(u.y/3),(u.z/3)⟩

theorem b_Triple_third_mem {u : BTriple} {_u : Triple}
    (ok_u : BTriple.mem u _u) :
    BTriple.mem (b_Triple_third u) (Triple.third _u) := by
  exact ⟨(Box.mem.div ok_u.x Box.three_mem),(Box.mem.div ok_u.y Box.three_mem),(Box.mem.div ok_u.z Box.three_mem)⟩

def b_cofDiag (r : BTriple) (a : BTriple) : BTriple :=
  (b_Triple_sub (b_Triple_cross r) (b_Triple_hadamard a a))

theorem b_cofDiag_mem {r : BTriple} {_r : Triple} {a : BTriple} {_a : Triple}
    (ok_r : BTriple.mem r _r)
    (ok_a : BTriple.mem a _a) :
    BTriple.mem (b_cofDiag r a) (cofDiag _r _a) := by
  exact (b_Triple_sub_mem (b_Triple_cross_mem ok_r) (b_Triple_hadamard_mem ok_a ok_a))

def b_cofOff (r : BTriple) (a : BTriple) : BTriple :=
  (b_Triple_sub (b_Triple_cross a) (b_Triple_hadamard r a))

theorem b_cofOff_mem {r : BTriple} {_r : Triple} {a : BTriple} {_a : Triple}
    (ok_r : BTriple.mem r _r)
    (ok_a : BTriple.mem a _a) :
    BTriple.mem (b_cofOff r a) (cofOff _r _a) := by
  exact (b_Triple_sub_mem (b_Triple_cross_mem ok_a) (b_Triple_hadamard_mem ok_r ok_a))

def b_cofDot (r : BTriple) (a : BTriple) (l : BTriple) (m : BTriple) : Box :=
  ((b_Triple_dot (b_cofDiag r a) l)+(b_Triple_dot (b_cofOff r a) m))

theorem b_cofDot_mem {r : BTriple} {_r : Triple} {a : BTriple} {_a : Triple} {l : BTriple} {_l : Triple} {m : BTriple} {_m : Triple}
    (ok_r : BTriple.mem r _r)
    (ok_a : BTriple.mem a _a)
    (ok_l : BTriple.mem l _l)
    (ok_m : BTriple.mem m _m) :
    Box.mem (b_cofDot r a l m) (cofDot _r _a _l _m) := by
  exact (Box.mem.add (b_Triple_dot_mem (b_cofDiag_mem ok_r ok_a) ok_l) (b_Triple_dot_mem (b_cofOff_mem ok_r ok_a) ok_m))

def b_gradD (r : BTriple) (a : BTriple) : BTriple :=
  (b_Triple_add (b_cofDiag r a) (b_Triple_nbr (b_cofOff r a)))

theorem b_gradD_mem {r : BTriple} {_r : Triple} {a : BTriple} {_a : Triple}
    (ok_r : BTriple.mem r _r)
    (ok_a : BTriple.mem a _a) :
    BTriple.mem (b_gradD r a) (gradD _r _a) := by
  exact (b_Triple_add_mem (b_cofDiag_mem ok_r ok_a) (b_Triple_nbr_mem (b_cofOff_mem ok_r ok_a)))

def b_halfS (r : BTriple) (a : BTriple) (l : BTriple) (m : BTriple) : BTriple :=
  (b_Triple_sub (b_Triple_sub (b_Triple_polar a m) (b_Triple_hadamard r m)) (b_Triple_twice (b_Triple_hadamard a l)))

theorem b_halfS_mem {r : BTriple} {_r : Triple} {a : BTriple} {_a : Triple} {l : BTriple} {_l : Triple} {m : BTriple} {_m : Triple}
    (ok_r : BTriple.mem r _r)
    (ok_a : BTriple.mem a _a)
    (ok_l : BTriple.mem l _l)
    (ok_m : BTriple.mem m _m) :
    BTriple.mem (b_halfS r a l m) (halfS _r _a _l _m) := by
  exact (b_Triple_sub_mem (b_Triple_sub_mem (b_Triple_polar_mem ok_a ok_m) (b_Triple_hadamard_mem ok_r ok_m)) (b_Triple_twice_mem (b_Triple_hadamard_mem ok_a ok_l)))

def b_gradS (r : BTriple) (a : BTriple) (l : BTriple) (m : BTriple) : BTriple :=
  (b_Triple_add (b_Triple_sub (b_Triple_polar r l) (b_Triple_hadamard a m)) (b_Triple_half (b_Triple_nbr (b_halfS r a l m))))

theorem b_gradS_mem {r : BTriple} {_r : Triple} {a : BTriple} {_a : Triple} {l : BTriple} {_l : Triple} {m : BTriple} {_m : Triple}
    (ok_r : BTriple.mem r _r)
    (ok_a : BTriple.mem a _a)
    (ok_l : BTriple.mem l _l)
    (ok_m : BTriple.mem m _m) :
    BTriple.mem (b_gradS r a l m) (gradS _r _a _l _m) := by
  exact (b_Triple_add_mem (b_Triple_sub_mem (b_Triple_polar_mem ok_r ok_l) (b_Triple_hadamard_mem ok_a ok_m)) (b_Triple_half_mem (b_Triple_nbr_mem (b_halfS_mem ok_r ok_a ok_l ok_m))))

def b_moveD (r : BTriple) (a : BTriple) (h : BTriple) : BTriple :=
  (b_Triple_add (b_Triple_add (b_Triple_twice (b_cofOff r a)) (b_Triple_sub (b_Triple_polar a h) (b_Triple_hadamard r h))) (b_Triple_twice (b_Triple_third (b_Triple_cross h))))

theorem b_moveD_mem {r : BTriple} {_r : Triple} {a : BTriple} {_a : Triple} {h : BTriple} {_h : Triple}
    (ok_r : BTriple.mem r _r)
    (ok_a : BTriple.mem a _a)
    (ok_h : BTriple.mem h _h) :
    BTriple.mem (b_moveD r a h) (moveD _r _a _h) := by
  exact (b_Triple_add_mem (b_Triple_add_mem (b_Triple_twice_mem (b_cofOff_mem ok_r ok_a)) (b_Triple_sub_mem (b_Triple_polar_mem ok_a ok_h) (b_Triple_hadamard_mem ok_r ok_h))) (b_Triple_twice_mem (b_Triple_third_mem (b_Triple_cross_mem ok_h))))

def b_moveS (r : BTriple) (a : BTriple) (l : BTriple) (m : BTriple) (h : BTriple) : BTriple :=
  (b_halfS r (b_Triple_add a (b_Triple_half h)) l m)

theorem b_moveS_mem {r : BTriple} {_r : Triple} {a : BTriple} {_a : Triple} {l : BTriple} {_l : Triple} {m : BTriple} {_m : Triple} {h : BTriple} {_h : Triple}
    (ok_r : BTriple.mem r _r)
    (ok_a : BTriple.mem a _a)
    (ok_l : BTriple.mem l _l)
    (ok_m : BTriple.mem m _m)
    (ok_h : BTriple.mem h _h) :
    BTriple.mem (b_moveS r a l m h) (moveS _r _a _l _m _h) := by
  exact (b_halfS_mem ok_r (b_Triple_add_mem ok_a (b_Triple_half_mem ok_h)) ok_l ok_m)

def j_Triple_sum (pad : Pad) (u : JTriple) : Jet :=
  (Jet.add pad (Jet.add pad u.x u.y) u.z)

theorem j_Triple_sum_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : JTriple} {_u : Triple}
    (ok_u : JTriple.mem X Y u _u) :
    Jet.mem X Y (j_Triple_sum pad u) (Triple.sum _u) := by
  exact (tile.add (tile.add ok_u.x ok_u.y) ok_u.z)

def j_Triple_dot (pad : Pad) (u : JTriple) (v : JTriple) : Jet :=
  (Jet.add pad (Jet.add pad (Jet.mul pad u.x v.x) (Jet.mul pad u.y v.y)) (Jet.mul pad u.z v.z))

theorem j_Triple_dot_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : JTriple} {_u : Triple} {v : JTriple} {_v : Triple}
    (ok_u : JTriple.mem X Y u _u)
    (ok_v : JTriple.mem X Y v _v) :
    Jet.mem X Y (j_Triple_dot pad u v) (Triple.dot _u _v) := by
  exact (tile.add (tile.add (tile.mul ok_u.x ok_v.x) (tile.mul ok_u.y ok_v.y)) (tile.mul ok_u.z ok_v.z))

def j_Triple_add (pad : Pad) (u : JTriple) (v : JTriple) : JTriple :=
  ⟨(Jet.add pad u.x v.x),(Jet.add pad u.y v.y),(Jet.add pad u.z v.z)⟩

theorem j_Triple_add_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : JTriple} {_u : Triple} {v : JTriple} {_v : Triple}
    (ok_u : JTriple.mem X Y u _u)
    (ok_v : JTriple.mem X Y v _v) :
    JTriple.mem X Y (j_Triple_add pad u v) (Triple.add _u _v) := by
  exact ⟨(tile.add ok_u.x ok_v.x),(tile.add ok_u.y ok_v.y),(tile.add ok_u.z ok_v.z)⟩

def j_Triple_sub (pad : Pad) (u : JTriple) (v : JTriple) : JTriple :=
  ⟨(Jet.sub pad u.x v.x),(Jet.sub pad u.y v.y),(Jet.sub pad u.z v.z)⟩

theorem j_Triple_sub_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : JTriple} {_u : Triple} {v : JTriple} {_v : Triple}
    (ok_u : JTriple.mem X Y u _u)
    (ok_v : JTriple.mem X Y v _v) :
    JTriple.mem X Y (j_Triple_sub pad u v) (Triple.sub _u _v) := by
  exact ⟨(tile.sub ok_u.x ok_v.x),(tile.sub ok_u.y ok_v.y),(tile.sub ok_u.z ok_v.z)⟩

def j_Triple_half (pad : Pad) (u : JTriple) : JTriple :=
  ⟨(Jet.div pad u.x (Jet.const 2)),(Jet.div pad u.y (Jet.const 2)),(Jet.div pad u.z (Jet.const 2))⟩

theorem j_Triple_half_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : JTriple} {_u : Triple}
    (ok_u : JTriple.mem X Y u _u) :
    JTriple.mem X Y (j_Triple_half pad u) (Triple.half _u) := by
  exact ⟨(tile.div ok_u.x (tile.const Box.two_mem)),(tile.div ok_u.y (tile.const Box.two_mem)),(tile.div ok_u.z (tile.const Box.two_mem))⟩

def j_Triple_nbr (pad : Pad) (u : JTriple) : JTriple :=
  ⟨(Jet.add pad u.y u.z),(Jet.add pad u.z u.x),(Jet.add pad u.x u.y)⟩

theorem j_Triple_nbr_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : JTriple} {_u : Triple}
    (ok_u : JTriple.mem X Y u _u) :
    JTriple.mem X Y (j_Triple_nbr pad u) (Triple.nbr _u) := by
  exact ⟨(tile.add ok_u.y ok_u.z),(tile.add ok_u.z ok_u.x),(tile.add ok_u.x ok_u.y)⟩

def j_Triple_cross (pad : Pad) (u : JTriple) : JTriple :=
  ⟨(Jet.mul pad u.y u.z),(Jet.mul pad u.z u.x),(Jet.mul pad u.x u.y)⟩

theorem j_Triple_cross_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : JTriple} {_u : Triple}
    (ok_u : JTriple.mem X Y u _u) :
    JTriple.mem X Y (j_Triple_cross pad u) (Triple.cross _u) := by
  exact ⟨(tile.mul ok_u.y ok_u.z),(tile.mul ok_u.z ok_u.x),(tile.mul ok_u.x ok_u.y)⟩

def j_Triple_hadamard (pad : Pad) (u : JTriple) (v : JTriple) : JTriple :=
  ⟨(Jet.mul pad u.x v.x),(Jet.mul pad u.y v.y),(Jet.mul pad u.z v.z)⟩

theorem j_Triple_hadamard_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : JTriple} {_u : Triple} {v : JTriple} {_v : Triple}
    (ok_u : JTriple.mem X Y u _u)
    (ok_v : JTriple.mem X Y v _v) :
    JTriple.mem X Y (j_Triple_hadamard pad u v) (Triple.hadamard _u _v) := by
  exact ⟨(tile.mul ok_u.x ok_v.x),(tile.mul ok_u.y ok_v.y),(tile.mul ok_u.z ok_v.z)⟩

def j_Triple_polar (pad : Pad) (u : JTriple) (v : JTriple) : JTriple :=
  ⟨(Jet.add pad (Jet.mul pad u.y v.z) (Jet.mul pad u.z v.y)),(Jet.add pad (Jet.mul pad u.z v.x) (Jet.mul pad u.x v.z)),(Jet.add pad (Jet.mul pad u.x v.y) (Jet.mul pad u.y v.x))⟩

theorem j_Triple_polar_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : JTriple} {_u : Triple} {v : JTriple} {_v : Triple}
    (ok_u : JTriple.mem X Y u _u)
    (ok_v : JTriple.mem X Y v _v) :
    JTriple.mem X Y (j_Triple_polar pad u v) (Triple.polar _u _v) := by
  exact ⟨(tile.add (tile.mul ok_u.y ok_v.z) (tile.mul ok_u.z ok_v.y)),(tile.add (tile.mul ok_u.z ok_v.x) (tile.mul ok_u.x ok_v.z)),(tile.add (tile.mul ok_u.x ok_v.y) (tile.mul ok_u.y ok_v.x))⟩

def j_Triple_twice (pad : Pad) (u : JTriple) : JTriple :=
  ⟨(Jet.mul pad (Jet.const 2) u.x),(Jet.mul pad (Jet.const 2) u.y),(Jet.mul pad (Jet.const 2) u.z)⟩

theorem j_Triple_twice_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : JTriple} {_u : Triple}
    (ok_u : JTriple.mem X Y u _u) :
    JTriple.mem X Y (j_Triple_twice pad u) (Triple.twice _u) := by
  exact ⟨(tile.mul (tile.const Box.two_mem) ok_u.x),(tile.mul (tile.const Box.two_mem) ok_u.y),(tile.mul (tile.const Box.two_mem) ok_u.z)⟩

def j_Triple_third (pad : Pad) (u : JTriple) : JTriple :=
  ⟨(Jet.div pad u.x (Jet.const 3)),(Jet.div pad u.y (Jet.const 3)),(Jet.div pad u.z (Jet.const 3))⟩

theorem j_Triple_third_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : JTriple} {_u : Triple}
    (ok_u : JTriple.mem X Y u _u) :
    JTriple.mem X Y (j_Triple_third pad u) (Triple.third _u) := by
  exact ⟨(tile.div ok_u.x (tile.const Box.three_mem)),(tile.div ok_u.y (tile.const Box.three_mem)),(tile.div ok_u.z (tile.const Box.three_mem))⟩

def j_cofDiag (pad : Pad) (r : JTriple) (a : JTriple) : JTriple :=
  (j_Triple_sub pad (j_Triple_cross pad r) (j_Triple_hadamard pad a a))

theorem j_cofDiag_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {r : JTriple} {_r : Triple} {a : JTriple} {_a : Triple}
    (ok_r : JTriple.mem X Y r _r)
    (ok_a : JTriple.mem X Y a _a) :
    JTriple.mem X Y (j_cofDiag pad r a) (cofDiag _r _a) := by
  exact (j_Triple_sub_mem tile (j_Triple_cross_mem tile ok_r) (j_Triple_hadamard_mem tile ok_a ok_a))

def j_cofOff (pad : Pad) (r : JTriple) (a : JTriple) : JTriple :=
  (j_Triple_sub pad (j_Triple_cross pad a) (j_Triple_hadamard pad r a))

theorem j_cofOff_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {r : JTriple} {_r : Triple} {a : JTriple} {_a : Triple}
    (ok_r : JTriple.mem X Y r _r)
    (ok_a : JTriple.mem X Y a _a) :
    JTriple.mem X Y (j_cofOff pad r a) (cofOff _r _a) := by
  exact (j_Triple_sub_mem tile (j_Triple_cross_mem tile ok_a) (j_Triple_hadamard_mem tile ok_r ok_a))

def j_cofDot (pad : Pad) (r : JTriple) (a : JTriple) (l : JTriple) (m : JTriple) : Jet :=
  (Jet.add pad (j_Triple_dot pad (j_cofDiag pad r a) l) (j_Triple_dot pad (j_cofOff pad r a) m))

theorem j_cofDot_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {r : JTriple} {_r : Triple} {a : JTriple} {_a : Triple} {l : JTriple} {_l : Triple} {m : JTriple} {_m : Triple}
    (ok_r : JTriple.mem X Y r _r)
    (ok_a : JTriple.mem X Y a _a)
    (ok_l : JTriple.mem X Y l _l)
    (ok_m : JTriple.mem X Y m _m) :
    Jet.mem X Y (j_cofDot pad r a l m) (cofDot _r _a _l _m) := by
  exact (tile.add (j_Triple_dot_mem tile (j_cofDiag_mem tile ok_r ok_a) ok_l) (j_Triple_dot_mem tile (j_cofOff_mem tile ok_r ok_a) ok_m))

end Mirror
end Boost.Chord
