/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Assess

namespace Boost.Chord
namespace Mirror

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

structure QLeg where
  s : Quad
  t : Quad
  m : Quad
  f : Quad

structure QLeg.mem (X Y : ℝ) (d : QLeg) (a : Leg) : Prop where
  s : Quad.mem X Y d.s a.s
  t : Quad.mem X Y d.t a.t
  m : Quad.mem X Y d.m a.m
  f : Quad.mem X Y d.f a.f

def QLeg.val (d : QLeg) : BLeg := ⟨d.s.val.val,d.t.val.val,d.m.val.val,d.f.val.val⟩

theorem QLeg.mem.val {X Y : ℝ} {d : QLeg} {a : Leg} (h : QLeg.mem X Y d a) :
    BLeg.mem d.val a := ⟨h.s.val.val,h.t.val.val,h.m.val.val,h.f.val.val⟩

def BLeg.quad (d : BLeg) : QLeg := ⟨Quad.const d.s,Quad.const d.t,Quad.const d.m,Quad.const d.f⟩

theorem BLeg.mem.quad {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {d : BLeg} {a : Leg} (h : BLeg.mem d a) :
    QLeg.mem X Y d.quad a := ⟨tile.quad h.s,tile.quad h.t,tile.quad h.m,tile.quad h.f⟩

structure QTriple where
  x : Quad
  y : Quad
  z : Quad

structure QTriple.mem (X Y : ℝ) (d : QTriple) (a : Triple) : Prop where
  x : Quad.mem X Y d.x a.x
  y : Quad.mem X Y d.y a.y
  z : Quad.mem X Y d.z a.z

def QTriple.val (d : QTriple) : BTriple := ⟨d.x.val.val,d.y.val.val,d.z.val.val⟩

theorem QTriple.mem.val {X Y : ℝ} {d : QTriple} {a : Triple} (h : QTriple.mem X Y d a) :
    BTriple.mem d.val a := ⟨h.x.val.val,h.y.val.val,h.z.val.val⟩

def BTriple.quad (d : BTriple) : QTriple := ⟨Quad.const d.x,Quad.const d.y,Quad.const d.z⟩

theorem BTriple.mem.quad {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {d : BTriple} {a : Triple} (h : BTriple.mem d a) :
    QTriple.mem X Y d.quad a := ⟨tile.quad h.x,tile.quad h.y,tile.quad h.z⟩

structure QPlan where
  g : Quad
  h : Quad
  da : Quad
  db : Quad
  dc : Quad
  sec : Quad
  M : Quad
  L0 : Quad
  L1 : Quad
  L2 : Quad

structure QPlan.mem (X Y : ℝ) (d : QPlan) (a : Plan) : Prop where
  g : Quad.mem X Y d.g a.g
  h : Quad.mem X Y d.h a.h
  da : Quad.mem X Y d.da a.da
  db : Quad.mem X Y d.db a.db
  dc : Quad.mem X Y d.dc a.dc
  sec : Quad.mem X Y d.sec a.sec
  M : Quad.mem X Y d.M a.M
  L0 : Quad.mem X Y d.L0 a.L0
  L1 : Quad.mem X Y d.L1 a.L1
  L2 : Quad.mem X Y d.L2 a.L2

def QPlan.val (d : QPlan) : BPlan := ⟨d.g.val.val,d.h.val.val,d.da.val.val,d.db.val.val,d.dc.val.val,d.sec.val.val,d.M.val.val,d.L0.val.val,d.L1.val.val,d.L2.val.val⟩

theorem QPlan.mem.val {X Y : ℝ} {d : QPlan} {a : Plan} (h : QPlan.mem X Y d a) :
    BPlan.mem d.val a := ⟨h.g.val.val,h.h.val.val,h.da.val.val,h.db.val.val,h.dc.val.val,h.sec.val.val,h.M.val.val,h.L0.val.val,h.L1.val.val,h.L2.val.val⟩

def BPlan.quad (d : BPlan) : QPlan := ⟨Quad.const d.g,Quad.const d.h,Quad.const d.da,Quad.const d.db,Quad.const d.dc,Quad.const d.sec,Quad.const d.M,Quad.const d.L0,Quad.const d.L1,Quad.const d.L2⟩

theorem BPlan.mem.quad {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {d : BPlan} {a : Plan} (h : BPlan.mem d a) :
    QPlan.mem X Y d.quad a := ⟨tile.quad h.g,tile.quad h.h,tile.quad h.da,tile.quad h.db,tile.quad h.dc,tile.quad h.sec,tile.quad h.M,tile.quad h.L0,tile.quad h.L1,tile.quad h.L2⟩

structure QProngs where
  g : Quad
  P : Quad
  Q : Quad

structure QProngs.mem (X Y : ℝ) (d : QProngs) (a : Prongs) : Prop where
  g : Quad.mem X Y d.g a.g
  P : Quad.mem X Y d.P a.P
  Q : Quad.mem X Y d.Q a.Q

def QProngs.val (d : QProngs) : BProngs := ⟨d.g.val.val,d.P.val.val,d.Q.val.val⟩

theorem QProngs.mem.val {X Y : ℝ} {d : QProngs} {a : Prongs} (h : QProngs.mem X Y d a) :
    BProngs.mem d.val a := ⟨h.g.val.val,h.P.val.val,h.Q.val.val⟩

def BProngs.quad (d : BProngs) : QProngs := ⟨Quad.const d.g,Quad.const d.P,Quad.const d.Q⟩

theorem BProngs.mem.quad {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {d : BProngs} {a : Prongs} (h : BProngs.mem d a) :
    QProngs.mem X Y d.quad a := ⟨tile.quad h.g,tile.quad h.P,tile.quad h.Q⟩

structure QPattern where
  e : Quad
  i : QLeg
  j : QLeg
  k : QLeg

structure QPattern.mem (X Y : ℝ) (d : QPattern) (a : Pattern) : Prop where
  e : Quad.mem X Y d.e a.e
  i : QLeg.mem X Y d.i a.i
  j : QLeg.mem X Y d.j a.j
  k : QLeg.mem X Y d.k a.k


def q_Triple_sum (pad : Pad) (u : QTriple) : Quad :=
  (Quad.add pad (Quad.add pad u.x u.y) u.z)

theorem q_Triple_sum_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : QTriple} {_u : Triple}
    (ok_u : QTriple.mem X Y u _u) :
    Quad.mem X Y (q_Triple_sum pad u) (Triple.sum _u) := by
  exact (tile.qadd (tile.qadd ok_u.x ok_u.y) ok_u.z)

def q_Triple_dot (pad : Pad) (u : QTriple) (v : QTriple) : Quad :=
  (Quad.add pad (Quad.add pad (Quad.mul pad u.x v.x) (Quad.mul pad u.y v.y)) (Quad.mul pad u.z v.z))

theorem q_Triple_dot_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : QTriple} {_u : Triple} {v : QTriple} {_v : Triple}
    (ok_u : QTriple.mem X Y u _u)
    (ok_v : QTriple.mem X Y v _v) :
    Quad.mem X Y (q_Triple_dot pad u v) (Triple.dot _u _v) := by
  exact (tile.qadd (tile.qadd (tile.qmul ok_u.x ok_v.x) (tile.qmul ok_u.y ok_v.y)) (tile.qmul ok_u.z ok_v.z))

def q_Triple_add (pad : Pad) (u : QTriple) (v : QTriple) : QTriple :=
  ⟨(Quad.add pad u.x v.x),(Quad.add pad u.y v.y),(Quad.add pad u.z v.z)⟩

theorem q_Triple_add_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : QTriple} {_u : Triple} {v : QTriple} {_v : Triple}
    (ok_u : QTriple.mem X Y u _u)
    (ok_v : QTriple.mem X Y v _v) :
    QTriple.mem X Y (q_Triple_add pad u v) (Triple.add _u _v) := by
  exact ⟨(tile.qadd ok_u.x ok_v.x),(tile.qadd ok_u.y ok_v.y),(tile.qadd ok_u.z ok_v.z)⟩

def q_Triple_sub (pad : Pad) (u : QTriple) (v : QTriple) : QTriple :=
  ⟨(Quad.sub pad u.x v.x),(Quad.sub pad u.y v.y),(Quad.sub pad u.z v.z)⟩

theorem q_Triple_sub_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : QTriple} {_u : Triple} {v : QTriple} {_v : Triple}
    (ok_u : QTriple.mem X Y u _u)
    (ok_v : QTriple.mem X Y v _v) :
    QTriple.mem X Y (q_Triple_sub pad u v) (Triple.sub _u _v) := by
  exact ⟨(tile.qsub ok_u.x ok_v.x),(tile.qsub ok_u.y ok_v.y),(tile.qsub ok_u.z ok_v.z)⟩

def q_Triple_half (pad : Pad) (u : QTriple) : QTriple :=
  ⟨(Quad.div pad u.x (Quad.const 2)),(Quad.div pad u.y (Quad.const 2)),(Quad.div pad u.z (Quad.const 2))⟩

theorem q_Triple_half_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : QTriple} {_u : Triple}
    (ok_u : QTriple.mem X Y u _u) :
    QTriple.mem X Y (q_Triple_half pad u) (Triple.half _u) := by
  exact ⟨(tile.qdiv ok_u.x (tile.quad Box.two_mem)),(tile.qdiv ok_u.y (tile.quad Box.two_mem)),(tile.qdiv ok_u.z (tile.quad Box.two_mem))⟩

def q_Triple_nbr (pad : Pad) (u : QTriple) : QTriple :=
  ⟨(Quad.add pad u.y u.z),(Quad.add pad u.z u.x),(Quad.add pad u.x u.y)⟩

theorem q_Triple_nbr_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : QTriple} {_u : Triple}
    (ok_u : QTriple.mem X Y u _u) :
    QTriple.mem X Y (q_Triple_nbr pad u) (Triple.nbr _u) := by
  exact ⟨(tile.qadd ok_u.y ok_u.z),(tile.qadd ok_u.z ok_u.x),(tile.qadd ok_u.x ok_u.y)⟩

def q_Triple_cross (pad : Pad) (u : QTriple) : QTriple :=
  ⟨(Quad.mul pad u.y u.z),(Quad.mul pad u.z u.x),(Quad.mul pad u.x u.y)⟩

theorem q_Triple_cross_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : QTriple} {_u : Triple}
    (ok_u : QTriple.mem X Y u _u) :
    QTriple.mem X Y (q_Triple_cross pad u) (Triple.cross _u) := by
  exact ⟨(tile.qmul ok_u.y ok_u.z),(tile.qmul ok_u.z ok_u.x),(tile.qmul ok_u.x ok_u.y)⟩

def q_Triple_hadamard (pad : Pad) (u : QTriple) (v : QTriple) : QTriple :=
  ⟨(Quad.mul pad u.x v.x),(Quad.mul pad u.y v.y),(Quad.mul pad u.z v.z)⟩

theorem q_Triple_hadamard_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : QTriple} {_u : Triple} {v : QTriple} {_v : Triple}
    (ok_u : QTriple.mem X Y u _u)
    (ok_v : QTriple.mem X Y v _v) :
    QTriple.mem X Y (q_Triple_hadamard pad u v) (Triple.hadamard _u _v) := by
  exact ⟨(tile.qmul ok_u.x ok_v.x),(tile.qmul ok_u.y ok_v.y),(tile.qmul ok_u.z ok_v.z)⟩

def q_Triple_polar (pad : Pad) (u : QTriple) (v : QTriple) : QTriple :=
  ⟨(Quad.add pad (Quad.mul pad u.y v.z) (Quad.mul pad u.z v.y)),(Quad.add pad (Quad.mul pad u.z v.x) (Quad.mul pad u.x v.z)),(Quad.add pad (Quad.mul pad u.x v.y) (Quad.mul pad u.y v.x))⟩

theorem q_Triple_polar_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : QTriple} {_u : Triple} {v : QTriple} {_v : Triple}
    (ok_u : QTriple.mem X Y u _u)
    (ok_v : QTriple.mem X Y v _v) :
    QTriple.mem X Y (q_Triple_polar pad u v) (Triple.polar _u _v) := by
  exact ⟨(tile.qadd (tile.qmul ok_u.y ok_v.z) (tile.qmul ok_u.z ok_v.y)),(tile.qadd (tile.qmul ok_u.z ok_v.x) (tile.qmul ok_u.x ok_v.z)),(tile.qadd (tile.qmul ok_u.x ok_v.y) (tile.qmul ok_u.y ok_v.x))⟩

def q_Triple_twice (pad : Pad) (u : QTriple) : QTriple :=
  ⟨(Quad.mul pad (Quad.const 2) u.x),(Quad.mul pad (Quad.const 2) u.y),(Quad.mul pad (Quad.const 2) u.z)⟩

theorem q_Triple_twice_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : QTriple} {_u : Triple}
    (ok_u : QTriple.mem X Y u _u) :
    QTriple.mem X Y (q_Triple_twice pad u) (Triple.twice _u) := by
  exact ⟨(tile.qmul (tile.quad Box.two_mem) ok_u.x),(tile.qmul (tile.quad Box.two_mem) ok_u.y),(tile.qmul (tile.quad Box.two_mem) ok_u.z)⟩

def q_Triple_third (pad : Pad) (u : QTriple) : QTriple :=
  ⟨(Quad.div pad u.x (Quad.const 3)),(Quad.div pad u.y (Quad.const 3)),(Quad.div pad u.z (Quad.const 3))⟩

theorem q_Triple_third_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {u : QTriple} {_u : Triple}
    (ok_u : QTriple.mem X Y u _u) :
    QTriple.mem X Y (q_Triple_third pad u) (Triple.third _u) := by
  exact ⟨(tile.qdiv ok_u.x (tile.quad Box.three_mem)),(tile.qdiv ok_u.y (tile.quad Box.three_mem)),(tile.qdiv ok_u.z (tile.quad Box.three_mem))⟩

def q_cofDiag (pad : Pad) (r : QTriple) (a : QTriple) : QTriple :=
  (q_Triple_sub pad (q_Triple_cross pad r) (q_Triple_hadamard pad a a))

theorem q_cofDiag_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {r : QTriple} {_r : Triple} {a : QTriple} {_a : Triple}
    (ok_r : QTriple.mem X Y r _r)
    (ok_a : QTriple.mem X Y a _a) :
    QTriple.mem X Y (q_cofDiag pad r a) (cofDiag _r _a) := by
  exact (q_Triple_sub_mem tile (q_Triple_cross_mem tile ok_r) (q_Triple_hadamard_mem tile ok_a ok_a))

def q_cofOff (pad : Pad) (r : QTriple) (a : QTriple) : QTriple :=
  (q_Triple_sub pad (q_Triple_cross pad a) (q_Triple_hadamard pad r a))

theorem q_cofOff_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {r : QTriple} {_r : Triple} {a : QTriple} {_a : Triple}
    (ok_r : QTriple.mem X Y r _r)
    (ok_a : QTriple.mem X Y a _a) :
    QTriple.mem X Y (q_cofOff pad r a) (cofOff _r _a) := by
  exact (q_Triple_sub_mem tile (q_Triple_cross_mem tile ok_a) (q_Triple_hadamard_mem tile ok_r ok_a))

def q_cofDot (pad : Pad) (r : QTriple) (a : QTriple) (l : QTriple) (m : QTriple) : Quad :=
  (Quad.add pad (q_Triple_dot pad (q_cofDiag pad r a) l) (q_Triple_dot pad (q_cofOff pad r a) m))

theorem q_cofDot_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {r : QTriple} {_r : Triple} {a : QTriple} {_a : Triple} {l : QTriple} {_l : Triple} {m : QTriple} {_m : Triple}
    (ok_r : QTriple.mem X Y r _r)
    (ok_a : QTriple.mem X Y a _a)
    (ok_l : QTriple.mem X Y l _l)
    (ok_m : QTriple.mem X Y m _m) :
    Quad.mem X Y (q_cofDot pad r a l m) (cofDot _r _a _l _m) := by
  exact (tile.qadd (q_Triple_dot_mem tile (q_cofDiag_mem tile ok_r ok_a) ok_l) (q_Triple_dot_mem tile (q_cofOff_mem tile ok_r ok_a) ok_m))

def q_spine (pad : Pad) (e : Quad) (i : QLeg) (j : QLeg) (k : QLeg) : Quad :=
  (Quad.sub pad (Quad.mul pad i.s i.s) (Quad.div pad (Quad.mul pad (Quad.mul pad e i.t) (Quad.mul pad (Quad.add pad j.t k.t) (Quad.add pad j.t k.t))) (Quad.mul pad (Quad.mul pad (Quad.const 4) j.t) k.t)))

theorem q_spine_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {e : Quad} {_e : ℝ} {i : QLeg} {_i : Leg} {j : QLeg} {_j : Leg} {k : QLeg} {_k : Leg}
    (ok_e : Quad.mem X Y e _e)
    (ok_i : QLeg.mem X Y i _i)
    (ok_j : QLeg.mem X Y j _j)
    (ok_k : QLeg.mem X Y k _k) :
    Quad.mem X Y (q_spine pad e i j k) (spine _e _i _j _k) := by
  exact (tile.qsub (tile.qsq ok_i.s) (tile.qdiv (tile.qmul (tile.qmul ok_e ok_i.t) (tile.qsq (tile.qadd ok_j.t ok_k.t))) (tile.qmul (tile.qmul (tile.quad Box.four_mem) ok_j.t) ok_k.t)))

def q_norm (pad : Pad) (e : Quad) (i : QLeg) (j : QLeg) (k : QLeg) : Quad :=
  let p : Quad := (q_spine pad e i j k)
  let q : Quad := (q_spine pad e j k i)
  let r : Quad := (q_spine pad e k i j)
  (Quad.add pad (Quad.add pad (Quad.add pad (Quad.mul pad (Quad.mul pad j.m j.m) r) (Quad.mul pad (Quad.mul pad k.m k.m) q)) (Quad.mul pad (Quad.mul pad j.m k.m) (Quad.sub pad (Quad.add pad q r) p))) (Quad.div pad (Quad.mul pad (Quad.mul pad e j.t) k.t) (Quad.mul pad (Quad.const 4) i.t)))

theorem q_norm_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {e : Quad} {_e : ℝ} {i : QLeg} {_i : Leg} {j : QLeg} {_j : Leg} {k : QLeg} {_k : Leg}
    (ok_e : Quad.mem X Y e _e)
    (ok_i : QLeg.mem X Y i _i)
    (ok_j : QLeg.mem X Y j _j)
    (ok_k : QLeg.mem X Y k _k) :
    Quad.mem X Y (q_norm pad e i j k) (norm _e _i _j _k) := by
  have ok_p := (q_spine_mem tile ok_e ok_i ok_j ok_k)
  have ok_q := (q_spine_mem tile ok_e ok_j ok_k ok_i)
  have ok_r := (q_spine_mem tile ok_e ok_k ok_i ok_j)
  exact (tile.qadd (tile.qadd (tile.qadd (tile.qmul (tile.qsq ok_j.m) ok_r) (tile.qmul (tile.qsq ok_k.m) ok_q)) (tile.qmul (tile.qmul ok_j.m ok_k.m) (tile.qsub (tile.qadd ok_q ok_r) ok_p))) (tile.qdiv (tile.qmul (tile.qmul ok_e ok_j.t) ok_k.t) (tile.qmul (tile.quad Box.four_mem) ok_i.t)))

def q_area (pad : Pad) (e : Quad) (i : QLeg) (j : QLeg) (k : QLeg) : Quad :=
  let p : Quad := (q_spine pad e i j k)
  let q : Quad := (q_spine pad e j k i)
  let r : Quad := (q_spine pad e k i j)
  (Quad.sub pad (Quad.mul pad p q) (Quad.div pad (Quad.mul pad (Quad.sub pad (Quad.add pad p q) r) (Quad.sub pad (Quad.add pad p q) r)) (Quad.const 4)))

theorem q_area_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {e : Quad} {_e : ℝ} {i : QLeg} {_i : Leg} {j : QLeg} {_j : Leg} {k : QLeg} {_k : Leg}
    (ok_e : Quad.mem X Y e _e)
    (ok_i : QLeg.mem X Y i _i)
    (ok_j : QLeg.mem X Y j _j)
    (ok_k : QLeg.mem X Y k _k) :
    Quad.mem X Y (q_area pad e i j k) (area _e _i _j _k) := by
  have ok_p := (q_spine_mem tile ok_e ok_i ok_j ok_k)
  have ok_q := (q_spine_mem tile ok_e ok_j ok_k ok_i)
  have ok_r := (q_spine_mem tile ok_e ok_k ok_i ok_j)
  exact (tile.qsub (tile.qmul ok_p ok_q) (tile.qdiv (tile.qsq (tile.qsub (tile.qadd ok_p ok_q) ok_r)) (tile.quad Box.four_mem)))

def q_vol (pad : Pad) (e : Quad) (i : QLeg) (j : QLeg) (k : QLeg) : Quad :=
  (Quad.mul pad (Quad.mul pad (Quad.mul pad (Quad.mul pad (Quad.mul pad e i.t) j.t) k.t) (Quad.mul pad i.f i.f)) (q_area pad e i j k))

theorem q_vol_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {e : Quad} {_e : ℝ} {i : QLeg} {_i : Leg} {j : QLeg} {_j : Leg} {k : QLeg} {_k : Leg}
    (ok_e : Quad.mem X Y e _e)
    (ok_i : QLeg.mem X Y i _i)
    (ok_j : QLeg.mem X Y j _j)
    (ok_k : QLeg.mem X Y k _k) :
    Quad.mem X Y (q_vol pad e i j k) (vol _e _i _j _k) := by
  exact (tile.qmul (tile.qmul (tile.qmul (tile.qmul (tile.qmul ok_e ok_i.t) ok_j.t) ok_k.t) (tile.qsq ok_i.f)) (q_area_mem tile ok_e ok_i ok_j ok_k))

def q_groundR (pad : Pad) (e : Quad) (i : QLeg) (j : QLeg) (k : QLeg) : QTriple :=
  ⟨(q_norm pad e i j k),(q_norm pad e j k i),(q_norm pad e k i j)⟩

theorem q_groundR_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {e : Quad} {_e : ℝ} {i : QLeg} {_i : Leg} {j : QLeg} {_j : Leg} {k : QLeg} {_k : Leg}
    (ok_e : Quad.mem X Y e _e)
    (ok_i : QLeg.mem X Y i _i)
    (ok_j : QLeg.mem X Y j _j)
    (ok_k : QLeg.mem X Y k _k) :
    QTriple.mem X Y (q_groundR pad e i j k) (groundR _e _i _j _k) := by
  exact ⟨(q_norm_mem tile ok_e ok_i ok_j ok_k),(q_norm_mem tile ok_e ok_j ok_k ok_i),(q_norm_mem tile ok_e ok_k ok_i ok_j)⟩

def q_groundA (pad : Pad) (e : Quad) (P : Quad) (i : QLeg) (j : QLeg) (k : QLeg) (r : QTriple) : QTriple :=
  ⟨(Quad.div pad (Quad.sub pad (Quad.add pad r.y r.z) (Quad.mul pad (Quad.sub pad (Quad.sub pad i.s e) P) (Quad.sub pad (Quad.sub pad i.s e) P))) (Quad.const 2)),(Quad.div pad (Quad.sub pad (Quad.add pad r.z r.x) (Quad.mul pad j.s j.s)) (Quad.const 2)),(Quad.div pad (Quad.sub pad (Quad.add pad r.x r.y) (Quad.mul pad k.s k.s)) (Quad.const 2))⟩

theorem q_groundA_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {e : Quad} {_e : ℝ} {P : Quad} {_P : ℝ} {i : QLeg} {_i : Leg} {j : QLeg} {_j : Leg} {k : QLeg} {_k : Leg} {r : QTriple} {_r : Triple}
    (ok_e : Quad.mem X Y e _e)
    (ok_P : Quad.mem X Y P _P)
    (ok_i : QLeg.mem X Y i _i)
    (ok_j : QLeg.mem X Y j _j)
    (ok_k : QLeg.mem X Y k _k)
    (ok_r : QTriple.mem X Y r _r) :
    QTriple.mem X Y (q_groundA pad e P i j k r) (groundA _e _P _i _j _k _r) := by
  exact ⟨(tile.qdiv (tile.qsub (tile.qadd ok_r.y ok_r.z) (tile.qsq (tile.qsub (tile.qsub ok_i.s ok_e) ok_P))) (tile.quad Box.two_mem)),(tile.qdiv (tile.qsub (tile.qadd ok_r.z ok_r.x) (tile.qsq ok_j.s)) (tile.quad Box.two_mem)),(tile.qdiv (tile.qsub (tile.qadd ok_r.x ok_r.y) (tile.qsq ok_k.s)) (tile.quad Box.two_mem))⟩

def q_baseD (pad : Pad) (e : Quad) (P : Quad) (i : QLeg) (j : QLeg) (k : QLeg) (r : QTriple) (a : QTriple) : Quad :=
  let gap : Quad := (Quad.mul pad (Quad.sub pad (Quad.sub pad i.s e) (Quad.div pad P (Quad.const 2))) P)
  (Quad.add pad (q_vol pad e i j k) (Quad.mul pad gap (Quad.add pad (Quad.mul pad (Quad.const 2) (q_cofOff pad r a).x) (Quad.mul pad r.x gap))))

theorem q_baseD_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {e : Quad} {_e : ℝ} {P : Quad} {_P : ℝ} {i : QLeg} {_i : Leg} {j : QLeg} {_j : Leg} {k : QLeg} {_k : Leg} {r : QTriple} {_r : Triple} {a : QTriple} {_a : Triple}
    (ok_e : Quad.mem X Y e _e)
    (ok_P : Quad.mem X Y P _P)
    (ok_i : QLeg.mem X Y i _i)
    (ok_j : QLeg.mem X Y j _j)
    (ok_k : QLeg.mem X Y k _k)
    (ok_r : QTriple.mem X Y r _r)
    (ok_a : QTriple.mem X Y a _a) :
    Quad.mem X Y (q_baseD pad e P i j k r a) (baseD _e _P _i _j _k _r _a) := by
  have ok_gap := (tile.qmul (tile.qsub (tile.qsub ok_i.s ok_e) (tile.qdiv ok_P (tile.quad Box.two_mem))) ok_P)
  exact (tile.qadd (q_vol_mem tile ok_e ok_i ok_j ok_k) (tile.qmul ok_gap (tile.qadd (tile.qmul (tile.quad Box.two_mem) (q_cofOff_mem tile ok_r ok_a).x) (tile.qmul ok_r.x ok_gap))))

def q_sides (pad : Pad) (x : Quad) (y : Quad) (z : Quad) : Quad :=
  (Quad.sub pad (Quad.const 1) (Quad.div pad (Quad.mul pad y z) (Quad.mul pad (Quad.add pad x y) (Quad.add pad x z))))

theorem q_sides_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {x : Quad} {_x : ℝ} {y : Quad} {_y : ℝ} {z : Quad} {_z : ℝ}
    (ok_x : Quad.mem X Y x _x)
    (ok_y : Quad.mem X Y y _y)
    (ok_z : Quad.mem X Y z _z) :
    Quad.mem X Y (q_sides pad x y z) (sides _x _y _z) := by
  exact (tile.qsub (tile.quad Box.one_mem) (tile.qdiv (tile.qmul ok_y ok_z) (tile.qmul (tile.qadd ok_x ok_y) (tile.qadd ok_x ok_z))))

def q_measures (pad : Pad) (a : Quad) (b : Quad) (c : Quad) (x : Quad) (y : Quad) : QPattern :=
  let p : Quad := (q_sides pad x y (Quad.const 1))
  let q : Quad := (q_sides pad y (Quad.const 1) x)
  let r : Quad := (q_sides pad (Quad.const 1) x y)
  let e : Quad := (Quad.sub pad (Quad.add pad (Quad.add pad p q) r) (Quad.const 2))
  let d : Quad := (Quad.sub pad (Quad.mul pad (Quad.const 2) p) e)
  let f : Quad := (Quad.sub pad (Quad.mul pad (Quad.const 2) q) e)
  let t : Quad := (Quad.sub pad (Quad.mul pad (Quad.const 2) r) e)
  let N : Quad := (Quad.add pad (Quad.add pad (Quad.mul pad a d) (Quad.mul pad b f)) (Quad.mul pad c t))
  let M : Quad := (Quad.div pad (Quad.add pad (Quad.add pad a b) c) (Quad.const 2))
  ⟨e,⟨p,d,(Quad.div pad (Quad.mul pad a d) N),(Quad.div pad (Quad.sub pad M a) N)⟩,⟨q,f,(Quad.div pad (Quad.mul pad b f) N),(Quad.div pad (Quad.sub pad M b) N)⟩,⟨r,t,(Quad.div pad (Quad.mul pad c t) N),(Quad.div pad (Quad.sub pad M c) N)⟩⟩

theorem q_measures_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {a : Quad} {_a : ℝ} {b : Quad} {_b : ℝ} {c : Quad} {_c : ℝ} {x : Quad} {_x : ℝ} {y : Quad} {_y : ℝ}
    (ok_a : Quad.mem X Y a _a)
    (ok_b : Quad.mem X Y b _b)
    (ok_c : Quad.mem X Y c _c)
    (ok_x : Quad.mem X Y x _x)
    (ok_y : Quad.mem X Y y _y) :
    QPattern.mem X Y (q_measures pad a b c x y) (measures _a _b _c _x _y) := by
  have ok_p := (q_sides_mem tile ok_x ok_y (tile.quad Box.one_mem))
  have ok_q := (q_sides_mem tile ok_y (tile.quad Box.one_mem) ok_x)
  have ok_r := (q_sides_mem tile (tile.quad Box.one_mem) ok_x ok_y)
  have ok_e := (tile.qsub (tile.qadd (tile.qadd ok_p ok_q) ok_r) (tile.quad Box.two_mem))
  have ok_d := (tile.qsub (tile.qmul (tile.quad Box.two_mem) ok_p) ok_e)
  have ok_f := (tile.qsub (tile.qmul (tile.quad Box.two_mem) ok_q) ok_e)
  have ok_t := (tile.qsub (tile.qmul (tile.quad Box.two_mem) ok_r) ok_e)
  have ok_N := (tile.qadd (tile.qadd (tile.qmul ok_a ok_d) (tile.qmul ok_b ok_f)) (tile.qmul ok_c ok_t))
  have ok_M := (tile.qdiv (tile.qadd (tile.qadd ok_a ok_b) ok_c) (tile.quad Box.two_mem))
  exact ⟨ok_e,⟨ok_p,ok_d,(tile.qdiv (tile.qmul ok_a ok_d) ok_N),(tile.qdiv (tile.qsub ok_M ok_a) ok_N)⟩,⟨ok_q,ok_f,(tile.qdiv (tile.qmul ok_b ok_f) ok_N),(tile.qdiv (tile.qsub ok_M ok_b) ok_N)⟩,⟨ok_r,ok_t,(tile.qdiv (tile.qmul ok_c ok_t) ok_N),(tile.qdiv (tile.qsub ok_M ok_c) ok_N)⟩⟩

end Mirror
end Boost.Chord
