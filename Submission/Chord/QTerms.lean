/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.QData

namespace Boost.Chord
namespace Mirror

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def q_deploy (pad : Pad) (e : Quad) (i : QLeg) (j : QLeg) (k : QLeg) (z : QProngs) (u : QTriple) : QPlan :=
  let A : Quad := (Quad.mul pad (Quad.add pad e z.P) (Quad.sub pad i.t z.P))
  let C : Quad := (Quad.mul pad (Quad.add pad e z.Q) (Quad.sub pad k.t z.Q))
  let p : Quad := (Quad.mul pad z.P (Quad.sub pad (Quad.sub pad i.t e) z.P))
  let q : Quad := (Quad.mul pad z.Q (Quad.sub pad (Quad.sub pad k.t e) z.Q))
  let dc : Quad := (Quad.div pad (Quad.mul pad j.t p) A)
  let da : Quad := (Quad.div pad (Quad.mul pad j.t q) C)
  let M : Quad := (Quad.mul pad i.t q)
  let db : Quad := (Quad.div pad (Quad.sub pad (Quad.mul pad k.t p) M) A)
  let sec : Quad := (Quad.div pad (Quad.sub pad (Quad.mul pad (Quad.mul pad (Quad.mul pad k.f i.t) j.t) e) (Quad.div pad (Quad.mul pad z.g k.f) (Quad.mul pad (Quad.mul pad j.f j.f) k.t))) (Quad.const 2))
  let h : Quad := (Quad.mul pad j.f (Quad.add pad (Quad.div pad (Quad.mul pad M j.m) (Quad.const 2)) (Quad.mul pad db sec)))
  ⟨z.g,h,da,db,dc,sec,M,u.x,u.y,u.z⟩

theorem q_deploy_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {e : Quad} {_e : ℝ} {i : QLeg} {_i : Leg} {j : QLeg} {_j : Leg} {k : QLeg} {_k : Leg} {z : QProngs} {_z : Prongs} {u : QTriple} {_u : Triple}
    (ok_e : Quad.mem X Y e _e)
    (ok_i : QLeg.mem X Y i _i)
    (ok_j : QLeg.mem X Y j _j)
    (ok_k : QLeg.mem X Y k _k)
    (ok_z : QProngs.mem X Y z _z)
    (ok_u : QTriple.mem X Y u _u) :
    QPlan.mem X Y (q_deploy pad e i j k z u) (deploy _e _i _j _k _z _u) := by
  have ok_A := (tile.qmul (tile.qadd ok_e ok_z.P) (tile.qsub ok_i.t ok_z.P))
  have ok_C := (tile.qmul (tile.qadd ok_e ok_z.Q) (tile.qsub ok_k.t ok_z.Q))
  have ok_p := (tile.qmul ok_z.P (tile.qsub (tile.qsub ok_i.t ok_e) ok_z.P))
  have ok_q := (tile.qmul ok_z.Q (tile.qsub (tile.qsub ok_k.t ok_e) ok_z.Q))
  have ok_dc := (tile.qdiv (tile.qmul ok_j.t ok_p) ok_A)
  have ok_da := (tile.qdiv (tile.qmul ok_j.t ok_q) ok_C)
  have ok_M := (tile.qmul ok_i.t ok_q)
  have ok_db := (tile.qdiv (tile.qsub (tile.qmul ok_k.t ok_p) ok_M) ok_A)
  have ok_sec := (tile.qdiv (tile.qsub (tile.qmul (tile.qmul (tile.qmul ok_k.f ok_i.t) ok_j.t) ok_e) (tile.qdiv (tile.qmul ok_z.g ok_k.f) (tile.qmul (tile.qsq ok_j.f) ok_k.t))) (tile.quad Box.two_mem))
  have ok_h := (tile.qmul ok_j.f (tile.qadd (tile.qdiv (tile.qmul ok_M ok_j.m) (tile.quad Box.two_mem)) (tile.qmul ok_db ok_sec)))
  exact ⟨ok_z.g,ok_h,ok_da,ok_db,ok_dc,ok_sec,ok_M,ok_u.x,ok_u.y,ok_u.z⟩

def q_bonus (pad : Pad) (e : Quad) (i : QLeg) (j : QLeg) (k : QLeg) (p : QPlan) : Quad :=
  (Quad.sub pad (Quad.mul pad (Quad.add pad (Quad.mul pad p.da i.f) (Quad.mul pad p.dc k.f)) (Quad.sub pad (Quad.mul pad (Quad.mul pad (Quad.mul pad j.f i.t) k.t) e) (Quad.div pad (Quad.add pad p.h (Quad.mul pad (Quad.sub pad p.g p.h) (Quad.mul pad (Quad.div pad j.f k.f) (Quad.div pad j.f k.f)))) (Quad.mul pad j.f j.t)))) (Quad.mul pad (Quad.const 2) (Quad.sub pad p.g p.h)))

theorem q_bonus_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {e : Quad} {_e : ℝ} {i : QLeg} {_i : Leg} {j : QLeg} {_j : Leg} {k : QLeg} {_k : Leg} {p : QPlan} {_p : Plan}
    (ok_e : Quad.mem X Y e _e)
    (ok_i : QLeg.mem X Y i _i)
    (ok_j : QLeg.mem X Y j _j)
    (ok_k : QLeg.mem X Y k _k)
    (ok_p : QPlan.mem X Y p _p) :
    Quad.mem X Y (q_bonus pad e i j k p) (bonus _e _i _j _k _p) := by
  exact (tile.qsub (tile.qmul (tile.qadd (tile.qmul ok_p.da ok_i.f) (tile.qmul ok_p.dc ok_k.f)) (tile.qsub (tile.qmul (tile.qmul (tile.qmul ok_j.f ok_i.t) ok_k.t) ok_e) (tile.qdiv (tile.qadd ok_p.h (tile.qmul (tile.qsub ok_p.g ok_p.h) (tile.qsq (tile.qdiv ok_j.f ok_k.f)))) (tile.qmul ok_j.f ok_j.t)))) (tile.qmul (tile.quad Box.two_mem) (tile.qsub ok_p.g ok_p.h)))

def q_var (pad : Pad) (e : Quad) (i : QLeg) (j : QLeg) (k : QLeg) : Quad :=
  (Quad.sub pad (Quad.add pad (Quad.add pad (Quad.mul pad (Quad.mul pad j.m k.m) (Quad.mul pad i.s i.s)) (Quad.mul pad (Quad.mul pad k.m i.m) (Quad.mul pad j.s j.s))) (Quad.mul pad (Quad.mul pad i.m j.m) (Quad.mul pad k.s k.s))) (Quad.mul pad (Quad.mul pad (Quad.mul pad (Quad.mul pad e i.t) j.t) k.t) (Quad.add pad (Quad.add pad (Quad.mul pad i.f j.f) (Quad.mul pad j.f k.f)) (Quad.mul pad k.f i.f))))

theorem q_var_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {e : Quad} {_e : ℝ} {i : QLeg} {_i : Leg} {j : QLeg} {_j : Leg} {k : QLeg} {_k : Leg}
    (ok_e : Quad.mem X Y e _e)
    (ok_i : QLeg.mem X Y i _i)
    (ok_j : QLeg.mem X Y j _j)
    (ok_k : QLeg.mem X Y k _k) :
    Quad.mem X Y (q_var pad e i j k) (var _e _i _j _k) := by
  exact (tile.qsub (tile.qadd (tile.qadd (tile.qmul (tile.qmul ok_j.m ok_k.m) (tile.qsq ok_i.s)) (tile.qmul (tile.qmul ok_k.m ok_i.m) (tile.qsq ok_j.s))) (tile.qmul (tile.qmul ok_i.m ok_j.m) (tile.qsq ok_k.s))) (tile.qmul (tile.qmul (tile.qmul (tile.qmul ok_e ok_i.t) ok_j.t) ok_k.t) (tile.qadd (tile.qadd (tile.qmul ok_i.f ok_j.f) (tile.qmul ok_j.f ok_k.f)) (tile.qmul ok_k.f ok_i.f))))

def q_savedBy (pad : Pad) (l : Quad) (m : Quad) (u : Quad) (v : Quad) (w : Quad) (K : Quad) (d : QPattern) : Quad :=
  let A : Quad := (Quad.sub pad K (Quad.add pad (Quad.mul pad l d.j.s) (Quad.mul pad m d.k.s)))
  let W : Quad := (Quad.add pad (Quad.add pad (Quad.div pad (Quad.mul pad u u) d.i.m) (Quad.div pad (Quad.mul pad v v) d.j.m)) (Quad.div pad (Quad.mul pad w w) d.k.m))
  (Quad.sub pad (q_var pad d.e d.i d.j d.k) (Quad.div pad (Quad.mul pad A A) W))

theorem q_savedBy_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {l : Quad} {_l : ℝ} {m : Quad} {_m : ℝ} {u : Quad} {_u : ℝ} {v : Quad} {_v : ℝ} {w : Quad} {_w : ℝ} {K : Quad} {_K : ℝ} {d : QPattern} {_d : Pattern}
    (ok_l : Quad.mem X Y l _l)
    (ok_m : Quad.mem X Y m _m)
    (ok_u : Quad.mem X Y u _u)
    (ok_v : Quad.mem X Y v _v)
    (ok_w : Quad.mem X Y w _w)
    (ok_K : Quad.mem X Y K _K)
    (ok_d : QPattern.mem X Y d _d) :
    Quad.mem X Y (q_savedBy pad l m u v w K d) (savedBy _l _m _u _v _w _K _d) := by
  have ok_A := (tile.qsub ok_K (tile.qadd (tile.qmul ok_l ok_d.j.s) (tile.qmul ok_m ok_d.k.s)))
  have ok_W := (tile.qadd (tile.qadd (tile.qdiv (tile.qsq ok_u) ok_d.i.m) (tile.qdiv (tile.qsq ok_v) ok_d.j.m)) (tile.qdiv (tile.qsq ok_w) ok_d.k.m))
  exact (tile.qsub (q_var_mem tile ok_d.e ok_d.i ok_d.j ok_d.k) (tile.qdiv (tile.qsq ok_A) ok_W))

def q_change (pad : Pad) (i : QLeg) (j : QLeg) (k : QLeg) (x : QTriple) : QTriple :=
  let u : Quad := (Quad.div pad x.x i.f)
  let v : Quad := (Quad.div pad x.y j.f)
  let w : Quad := (Quad.div pad x.z k.f)
  let n : Quad := (q_Triple_sum pad x)
  ⟨(Quad.add pad n (Quad.div pad (Quad.sub pad (Quad.sub pad u v) w) i.t)),(Quad.add pad n (Quad.div pad (Quad.sub pad (Quad.sub pad v w) u) j.t)),(Quad.add pad n (Quad.div pad (Quad.sub pad (Quad.sub pad w u) v) k.t))⟩

theorem q_change_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {i : QLeg} {_i : Leg} {j : QLeg} {_j : Leg} {k : QLeg} {_k : Leg} {x : QTriple} {_x : Triple}
    (ok_i : QLeg.mem X Y i _i)
    (ok_j : QLeg.mem X Y j _j)
    (ok_k : QLeg.mem X Y k _k)
    (ok_x : QTriple.mem X Y x _x) :
    QTriple.mem X Y (q_change pad i j k x) (change _i _j _k _x) := by
  have ok_u := (tile.qdiv ok_x.x ok_i.f)
  have ok_v := (tile.qdiv ok_x.y ok_j.f)
  have ok_w := (tile.qdiv ok_x.z ok_k.f)
  have ok_n := (q_Triple_sum_mem tile ok_x)
  exact ⟨(tile.qadd ok_n (tile.qdiv (tile.qsub (tile.qsub ok_u ok_v) ok_w) ok_i.t)),(tile.qadd ok_n (tile.qdiv (tile.qsub (tile.qsub ok_v ok_w) ok_u) ok_j.t)),(tile.qadd ok_n (tile.qdiv (tile.qsub (tile.qsub ok_w ok_u) ok_v) ok_k.t))⟩

def q_discr (pad : Pad) (r : QTriple) (a : QTriple) : Quad :=
  (Quad.sub pad (Quad.sub pad (Quad.sub pad (Quad.add pad (Quad.mul pad (Quad.mul pad r.x r.y) r.z) (Quad.mul pad (Quad.mul pad (Quad.mul pad (Quad.const 2) a.x) a.y) a.z)) (Quad.mul pad (Quad.mul pad r.x a.x) a.x)) (Quad.mul pad (Quad.mul pad r.y a.y) a.y)) (Quad.mul pad (Quad.mul pad r.z a.z) a.z))

theorem q_discr_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {r : QTriple} {_r : Triple} {a : QTriple} {_a : Triple}
    (ok_r : QTriple.mem X Y r _r)
    (ok_a : QTriple.mem X Y a _a) :
    Quad.mem X Y (q_discr pad r a) (discr _r _a) := by
  exact (tile.qsub (tile.qsub (tile.qsub (tile.qadd (tile.qmul (tile.qmul ok_r.x ok_r.y) ok_r.z) (tile.qmul (tile.qmul (tile.qmul (tile.quad Box.two_mem) ok_a.x) ok_a.y) ok_a.z)) (tile.qmul (tile.qmul ok_r.x ok_a.x) ok_a.x)) (tile.qmul (tile.qmul ok_r.y ok_a.y) ok_a.y)) (tile.qmul (tile.qmul ok_r.z ok_a.z) ok_a.z))

def q_value (pad : Pad) (r : QTriple) (a : QTriple) (u : QTriple) (o : QTriple) (c : Box) (H : Box) (P : Quad) : Quad :=
  (Quad.sub pad (Quad.sub pad (Quad.mul pad (Quad.const (3*c)) (q_discr pad r a)) (Quad.const ((c*c)*c))) (Quad.mul pad (Quad.mul pad (Quad.const H) P) (Quad.mul pad (q_cofDot pad r a u o) (q_cofDot pad r a u o))))

theorem q_value_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {r : QTriple} {_r : Triple} {a : QTriple} {_a : Triple} {u : QTriple} {_u : Triple} {o : QTriple} {_o : Triple} {c : Box} {_c : ℝ} {H : Box} {_H : ℝ} {P : Quad} {_P : ℝ}
    (ok_r : QTriple.mem X Y r _r)
    (ok_a : QTriple.mem X Y a _a)
    (ok_u : QTriple.mem X Y u _u)
    (ok_o : QTriple.mem X Y o _o)
    (ok_c : Box.mem c _c)
    (ok_H : Box.mem H _H)
    (ok_P : Quad.mem X Y P _P) :
    Quad.mem X Y (q_value pad r a u o c H P) (value _r _a _u _o _c _H _P) := by
  exact (tile.qsub (tile.qsub (tile.qmul (tile.quad (Box.mem.mul Box.three_mem ok_c)) (q_discr_mem tile ok_r ok_a)) (tile.quad (Box.mem.cube ok_c))) (tile.qmul (tile.qmul (tile.quad ok_H) ok_P) (tile.qsq (q_cofDot_mem tile ok_r ok_a ok_u ok_o))))

end Mirror
end Boost.Chord
