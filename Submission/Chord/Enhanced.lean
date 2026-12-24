/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Guardrail

namespace Boost.Chord
namespace Mirror

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def narrow (pad : Pad) (q : Quad) := Jet.put pad q.val q.val q.mid q.dx.val q.dy.val

theorem narrow_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {a : Quad} {u : ℝ}
    (h : Quad.mem X Y a u) : Jet.mem X Y (narrow pad a) u := by
  have step (ok : (narrow pad a).val.ok = true) :
      ∃ c d f : ℝ, a.mid.mem c ∧ a.dx.val.mem d ∧ a.dy.val.mem f ∧ c+X*d+Y*f = u := by
    change ((a.val.val.ok && a.val.val.ok) && (a.mid.ok && (pad.h.ok && a.dx.val.ok) &&
      (pad.k.ok && a.dy.val.ok))) = true at ok
    simp only [Bool.and_eq_true_iff] at ok
    obtain ⟨c,d,f,hc,hd,hf,eq⟩ := h.grad ok.1.1 ok.2.1.1
    exact ⟨c,d,f,hc,hd.val,hf.val,eq⟩
  refine ⟨fun ok => ?_,step⟩
  obtain ⟨c,d,f,hc,hd,hf,rfl⟩ := step ok
  exact (hc.add (tile.dx.mul hd) |>.add (tile.dy.mul hf)) (Bool.and_eq_true_iff.mp ok).2

def slim (pad : Pad) (q : QTriple) : JTriple :=
  ⟨narrow pad q.x,narrow pad q.y,narrow pad q.z⟩

theorem slim_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {a : QTriple} {u : Triple}
    (h : QTriple.mem X Y a u) : JTriple.mem X Y (slim pad a) u :=
  ⟨narrow_mem tile h.x,narrow_mem tile h.y,narrow_mem tile h.z⟩

def wide (q : QLeg) : JLeg := ⟨q.s.val,q.t.val,q.m.val,q.f.val⟩

theorem wide_mem {X Y : ℝ} {a : QLeg} {u : Leg} (h : QLeg.mem X Y a u) : JLeg.mem X Y (wide a) u :=
  ⟨h.s.val,h.t.val,h.m.val,h.f.val⟩

def j_gradD (pad : Pad) (r : JTriple) (a : JTriple) : JTriple :=
  (j_Triple_add pad (j_cofDiag pad r a) (j_Triple_nbr pad (j_cofOff pad r a)))

theorem j_gradD_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {r : JTriple} {_r : Triple} {a : JTriple} {_a : Triple}
    (ok_r : JTriple.mem X Y r _r)
    (ok_a : JTriple.mem X Y a _a) :
    JTriple.mem X Y (j_gradD pad r a) (gradD _r _a) := by
  exact (j_Triple_add_mem tile (j_cofDiag_mem tile ok_r ok_a) (j_Triple_nbr_mem tile (j_cofOff_mem tile ok_r ok_a)))

def j_halfS (pad : Pad) (r : JTriple) (a : JTriple) (l : JTriple) (m : JTriple) : JTriple :=
  (j_Triple_sub pad (j_Triple_sub pad (j_Triple_polar pad a m) (j_Triple_hadamard pad r m)) (j_Triple_twice pad (j_Triple_hadamard pad a l)))

theorem j_halfS_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {r : JTriple} {_r : Triple} {a : JTriple} {_a : Triple} {l : JTriple} {_l : Triple} {m : JTriple} {_m : Triple}
    (ok_r : JTriple.mem X Y r _r)
    (ok_a : JTriple.mem X Y a _a)
    (ok_l : JTriple.mem X Y l _l)
    (ok_m : JTriple.mem X Y m _m) :
    JTriple.mem X Y (j_halfS pad r a l m) (halfS _r _a _l _m) := by
  exact (j_Triple_sub_mem tile (j_Triple_sub_mem tile (j_Triple_polar_mem tile ok_a ok_m) (j_Triple_hadamard_mem tile ok_r ok_m)) (j_Triple_twice_mem tile (j_Triple_hadamard_mem tile ok_a ok_l)))

def j_gradS (pad : Pad) (r : JTriple) (a : JTriple) (l : JTriple) (m : JTriple) : JTriple :=
  (j_Triple_add pad (j_Triple_sub pad (j_Triple_polar pad r l) (j_Triple_hadamard pad a m)) (j_Triple_half pad (j_Triple_nbr pad (j_halfS pad r a l m))))

theorem j_gradS_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {r : JTriple} {_r : Triple} {a : JTriple} {_a : Triple} {l : JTriple} {_l : Triple} {m : JTriple} {_m : Triple}
    (ok_r : JTriple.mem X Y r _r)
    (ok_a : JTriple.mem X Y a _a)
    (ok_l : JTriple.mem X Y l _l)
    (ok_m : JTriple.mem X Y m _m) :
    JTriple.mem X Y (j_gradS pad r a l m) (gradS _r _a _l _m) := by
  exact (j_Triple_add_mem tile (j_Triple_sub_mem tile (j_Triple_polar_mem tile ok_r ok_l) (j_Triple_hadamard_mem tile ok_a ok_m)) (j_Triple_half_mem tile (j_Triple_nbr_mem tile (j_halfS_mem tile ok_r ok_a ok_l ok_m))))

def j_Triple_scale (pad : Pad) (s : Jet) (v : JTriple) : JTriple :=
  ⟨(Jet.mul pad s v.x),(Jet.mul pad s v.y),(Jet.mul pad s v.z)⟩

theorem j_Triple_scale_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {s : Jet} {_s : ℝ} {v : JTriple} {_v : Triple}
    (ok_s : Jet.mem X Y s _s)
    (ok_v : JTriple.mem X Y v _v) :
    JTriple.mem X Y (j_Triple_scale pad s v) (Triple.scale _s _v) := by
  exact ⟨(tile.mul ok_s ok_v.x),(tile.mul ok_s ok_v.y),(tile.mul ok_s ok_v.z)⟩

def j_midU (pad : Pad) (r1 : JTriple) (a1 : JTriple) (r2 : JTriple) (a2 : JTriple) (u : JTriple) (o : JTriple) (c : Jet) (H : Jet) (P : Jet) : JTriple :=
  let r : JTriple := (j_Triple_half pad (j_Triple_add pad r1 r2))
  let a : JTriple := (j_Triple_half pad (j_Triple_add pad a1 a2))
  let s : Jet := (Jet.add pad (j_cofDot pad r1 a1 u o) (j_cofDot pad r2 a2 u o))
  (j_Triple_sub pad (j_Triple_scale pad (Jet.mul pad (Jet.const 3) c) (j_gradD pad r a)) (j_Triple_scale pad (Jet.mul pad (Jet.mul pad H P) s) (j_gradS pad r a u o)))

theorem j_midU_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {r1 : JTriple} {_r1 : Triple} {a1 : JTriple} {_a1 : Triple} {r2 : JTriple} {_r2 : Triple} {a2 : JTriple} {_a2 : Triple} {u : JTriple} {_u : Triple} {o : JTriple} {_o : Triple} {c : Jet} {_c : ℝ} {H : Jet} {_H : ℝ} {P : Jet} {_P : ℝ}
    (ok_r1 : JTriple.mem X Y r1 _r1)
    (ok_a1 : JTriple.mem X Y a1 _a1)
    (ok_r2 : JTriple.mem X Y r2 _r2)
    (ok_a2 : JTriple.mem X Y a2 _a2)
    (ok_u : JTriple.mem X Y u _u)
    (ok_o : JTriple.mem X Y o _o)
    (ok_c : Jet.mem X Y c _c)
    (ok_H : Jet.mem X Y H _H)
    (ok_P : Jet.mem X Y P _P) :
    JTriple.mem X Y (j_midU pad r1 a1 r2 a2 u o c H P) (midU _r1 _a1 _r2 _a2 _u _o _c _H _P) := by
  have ok_r := (j_Triple_half_mem tile (j_Triple_add_mem tile ok_r1 ok_r2))
  have ok_a := (j_Triple_half_mem tile (j_Triple_add_mem tile ok_a1 ok_a2))
  have ok_s := (tile.add (j_cofDot_mem tile ok_r1 ok_a1 ok_u ok_o) (j_cofDot_mem tile ok_r2 ok_a2 ok_u ok_o))
  exact (j_Triple_sub_mem tile (j_Triple_scale_mem tile (tile.mul (tile.const Box.three_mem) ok_c) (j_gradD_mem tile ok_r ok_a)) (j_Triple_scale_mem tile (tile.mul (tile.mul ok_H ok_P) ok_s) (j_gradS_mem tile ok_r ok_a ok_u ok_o)))

def j_costs (pad : Pad) (i : JLeg) (j : JLeg) (k : JLeg) (U : JTriple) : JTriple :=
  let a : Jet := (Jet.div pad U.x i.t)
  let b : Jet := (Jet.div pad U.y j.t)
  let c : Jet := (Jet.div pad U.z k.t)
  let s : Jet := (j_Triple_sum pad U)
  ⟨(Jet.add pad s (Jet.div pad (Jet.sub pad (Jet.sub pad a b) c) i.f)),(Jet.add pad s (Jet.div pad (Jet.sub pad (Jet.sub pad b c) a) j.f)),(Jet.add pad s (Jet.div pad (Jet.sub pad (Jet.sub pad c a) b) k.f))⟩

theorem j_costs_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {i : JLeg} {_i : Leg} {j : JLeg} {_j : Leg} {k : JLeg} {_k : Leg} {U : JTriple} {_U : Triple}
    (ok_i : JLeg.mem X Y i _i)
    (ok_j : JLeg.mem X Y j _j)
    (ok_k : JLeg.mem X Y k _k)
    (ok_U : JTriple.mem X Y U _U) :
    JTriple.mem X Y (j_costs pad i j k U) (costs _i _j _k _U) := by
  have ok_a := (tile.div ok_U.x ok_i.t)
  have ok_b := (tile.div ok_U.y ok_j.t)
  have ok_c := (tile.div ok_U.z ok_k.t)
  have ok_s := (j_Triple_sum_mem tile ok_U)
  exact ⟨(tile.add ok_s (tile.div (tile.sub (tile.sub ok_a ok_b) ok_c) ok_i.f)),(tile.add ok_s (tile.div (tile.sub (tile.sub ok_b ok_c) ok_a) ok_j.f)),(tile.add ok_s (tile.div (tile.sub (tile.sub ok_c ok_a) ok_b) ok_k.f))⟩

def q_gradD (pad : Pad) (r : QTriple) (a : QTriple) : QTriple :=
  (q_Triple_add pad (q_cofDiag pad r a) (q_Triple_nbr pad (q_cofOff pad r a)))

theorem q_gradD_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {r : QTriple} {_r : Triple} {a : QTriple} {_a : Triple}
    (ok_r : QTriple.mem X Y r _r)
    (ok_a : QTriple.mem X Y a _a) :
    QTriple.mem X Y (q_gradD pad r a) (gradD _r _a) := by
  exact (q_Triple_add_mem tile (q_cofDiag_mem tile ok_r ok_a) (q_Triple_nbr_mem tile (q_cofOff_mem tile ok_r ok_a)))

private theorem shifts_zero (r a u o y : Triple) :
    let f := r.add y.half
    let q := a.add y.nbr.half.half
    discr (r.add y) (a.add y.nbr.half) = discr r a + (gradD f q).dot y ∧
    cofDot (r.add y) (a.add y.nbr.half) u o = cofDot r a u o + (gradS f q u o).dot y := by
  have hz (v : Triple) : v.add ⟨0,0,0⟩ = v := by simp [Triple.add]
  have hd (v : Triple) : v.dot ⟨0,0,0⟩ = 0 := by simp [Triple.dot]
  simpa only [hz, hd, add_zero] using shifts r a u o y ⟨0,0,0⟩

private theorem baseD_hinge {e : ℝ} {i j k : Leg} (hr : Rule e i j k) (P : ℝ) :
    let r := groundR e i j k
    let a := groundA e P i j k r
    baseD e P i j k r a = discr r a := by
  intro r a
  let g := (i.s-e-P/2)*P
  have hx : a.x-g = (r.y+r.z-(i.s-e)^2)/2 := by
    dsimp only [a, groundA, g]
    ring
  have hd : det3 r.x r.y r.z (a.x-g) a.y a.z = vol e i j k := by
    rw [hx]
    exact (nominal hr).2
  rw [baseD, ← hd]
  change det3 r.x r.y r.z (a.x-g) a.y a.z + g*(2*(cofOff r a).x+r.x*g) = discr r a
  dsimp only [discr, det3, cofOff, Triple.sub, Triple.cross, Triple.hadamard]
  ring


noncomputable def altD (e P : ℝ) (i j k : Leg) (d a z : Triple) : ℝ :=
  baseD e P i j k d a + (gradD (d.add z.half) (a.add z.nbr.half.half)).dot z

theorem altD_eq {e : ℝ} {i j k : Leg} (hr : Rule e i j k) (P : ℝ) (z : Triple) :
    let d := groundR e i j k
    let a := groundA e P i j k d
    altD e P i j k d a z = discr (d.add z) (a.add z.nbr.half) := by
  intro d a
  unfold altD
  rw [show baseD e P i j k d a = discr d a from baseD_hinge hr P]
  exact (shifts_zero d a d a z).1.symm

def q_altD (pad : Pad) (e : Quad) (P : Quad) (i : QLeg) (j : QLeg) (k : QLeg) (d : QTriple) (a : QTriple) (z : QTriple) : Quad :=
  (Quad.add pad (q_baseD pad e P i j k d a) (q_Triple_dot pad (q_gradD pad (q_Triple_add pad d (q_Triple_half pad z)) (q_Triple_add pad a (q_Triple_half pad (q_Triple_half pad (q_Triple_nbr pad z))))) z))

theorem q_altD_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {e : Quad} {_e : ℝ} {P : Quad} {_P : ℝ} {i : QLeg} {_i : Leg} {j : QLeg} {_j : Leg} {k : QLeg} {_k : Leg} {d : QTriple} {_d : Triple} {a : QTriple} {_a : Triple} {z : QTriple} {_z : Triple}
    (ok_e : Quad.mem X Y e _e)
    (ok_P : Quad.mem X Y P _P)
    (ok_i : QLeg.mem X Y i _i)
    (ok_j : QLeg.mem X Y j _j)
    (ok_k : QLeg.mem X Y k _k)
    (ok_d : QTriple.mem X Y d _d)
    (ok_a : QTriple.mem X Y a _a)
    (ok_z : QTriple.mem X Y z _z) :
    Quad.mem X Y (q_altD pad e P i j k d a z) (altD _e _P _i _j _k _d _a _z) := by
  exact (tile.qadd (q_baseD_mem tile ok_e ok_P ok_i ok_j ok_k ok_d ok_a) (q_Triple_dot_mem tile (q_gradD_mem tile (q_Triple_add_mem tile ok_d (q_Triple_half_mem tile ok_z)) (q_Triple_add_mem tile ok_a (q_Triple_half_mem tile (q_Triple_half_mem tile (q_Triple_nbr_mem tile ok_z))))) ok_z))

def q_newVal (pad : Pad) (D : Quad) (r : QTriple) (a : QTriple) (u : QTriple) (o : QTriple) (c : Box) (H : Box) (P : Quad) : Quad :=
  (Quad.sub pad (Quad.sub pad (Quad.mul pad (Quad.const (3*c)) D) (Quad.const ((c*c)*c))) (Quad.mul pad (Quad.mul pad (Quad.const H) P) (Quad.mul pad (q_cofDot pad r a u o) (q_cofDot pad r a u o))))

theorem q_newVal_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {D : Quad} {_D : ℝ} {r : QTriple} {_r : Triple} {a : QTriple} {_a : Triple} {u : QTriple} {_u : Triple} {o : QTriple} {_o : Triple} {c : Box} {_c : ℝ} {H : Box} {_H : ℝ} {P : Quad} {_P : ℝ}
    (ok_D : Quad.mem X Y D _D)
    (ok_r : QTriple.mem X Y r _r)
    (ok_a : QTriple.mem X Y a _a)
    (ok_u : QTriple.mem X Y u _u)
    (ok_o : QTriple.mem X Y o _o)
    (ok_c : Box.mem c _c)
    (ok_H : Box.mem H _H)
    (ok_P : Quad.mem X Y P _P) :
    Quad.mem X Y (q_newVal pad D r a u o c H P) (3*_c*_D - _c^3 - _H*_P*(cofDot _r _a _u _o)^2) := by
  exact (tile.qsub (tile.qsub (tile.qmul (tile.quad (Box.mem.mul Box.three_mem ok_c)) ok_D) (tile.quad (Box.mem.cube ok_c))) (tile.qmul (tile.qmul (tile.quad ok_H) ok_P) (tile.qsq (q_cofDot_mem tile ok_r ok_a ok_u ok_o))))

end Mirror
end Boost.Chord
