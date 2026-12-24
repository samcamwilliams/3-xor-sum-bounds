/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Rates
import Submission.Chord.Scan

namespace Boost.Chord
namespace Mirror

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

structure JPattern where
  e : Jet
  i : JLeg
  j : JLeg
  k : JLeg

structure JPattern.mem (X Y : ℝ) (b : JPattern) (a : Pattern) : Prop where
  e : Jet.mem X Y b.e a.e
  i : JLeg.mem X Y b.i a.i
  j : JLeg.mem X Y b.j a.j
  k : JLeg.mem X Y b.k a.k

def j_sides (pad : Pad) (x : Jet) (y : Jet) (z : Jet) : Jet :=
  (Jet.sub pad (Jet.const 1) (Jet.div pad (Jet.mul pad y z) (Jet.mul pad (Jet.add pad x y) (Jet.add pad x z))))

theorem j_sides_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {x : Jet} {_x : ℝ} {y : Jet} {_y : ℝ} {z : Jet} {_z : ℝ}
    (ok_x : Jet.mem X Y x _x)
    (ok_y : Jet.mem X Y y _y)
    (ok_z : Jet.mem X Y z _z) :
    Jet.mem X Y (j_sides pad x y z) (sides _x _y _z) := by
  exact (tile.sub (tile.const Box.one_mem) (tile.div (tile.mul ok_y ok_z) (tile.mul (tile.add ok_x ok_y) (tile.add ok_x ok_z))))

def j_measures (pad : Pad) (a : Jet) (b : Jet) (c : Jet) (x : Jet) (y : Jet) : JPattern :=
  let p : Jet := (j_sides pad x y (Jet.const 1))
  let q : Jet := (j_sides pad y (Jet.const 1) x)
  let r : Jet := (j_sides pad (Jet.const 1) x y)
  let e : Jet := (Jet.sub pad (Jet.add pad (Jet.add pad p q) r) (Jet.const 2))
  let d : Jet := (Jet.sub pad (Jet.mul pad (Jet.const 2) p) e)
  let f : Jet := (Jet.sub pad (Jet.mul pad (Jet.const 2) q) e)
  let t : Jet := (Jet.sub pad (Jet.mul pad (Jet.const 2) r) e)
  let N : Jet := (Jet.add pad (Jet.add pad (Jet.mul pad a d) (Jet.mul pad b f)) (Jet.mul pad c t))
  let M : Jet := (Jet.div pad (Jet.add pad (Jet.add pad a b) c) (Jet.const 2))
  ⟨e,⟨p,d,(Jet.div pad (Jet.mul pad a d) N),(Jet.div pad (Jet.sub pad M a) N)⟩,⟨q,f,(Jet.div pad (Jet.mul pad b f) N),(Jet.div pad (Jet.sub pad M b) N)⟩,⟨r,t,(Jet.div pad (Jet.mul pad c t) N),(Jet.div pad (Jet.sub pad M c) N)⟩⟩

theorem j_measures_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {a : Jet} {_a : ℝ} {b : Jet} {_b : ℝ} {c : Jet} {_c : ℝ} {x : Jet} {_x : ℝ} {y : Jet} {_y : ℝ}
    (ok_a : Jet.mem X Y a _a)
    (ok_b : Jet.mem X Y b _b)
    (ok_c : Jet.mem X Y c _c)
    (ok_x : Jet.mem X Y x _x)
    (ok_y : Jet.mem X Y y _y) :
    JPattern.mem X Y (j_measures pad a b c x y) (measures _a _b _c _x _y) := by
  have ok_p := (j_sides_mem tile ok_x ok_y (tile.const Box.one_mem))
  have ok_q := (j_sides_mem tile ok_y (tile.const Box.one_mem) ok_x)
  have ok_r := (j_sides_mem tile (tile.const Box.one_mem) ok_x ok_y)
  have ok_e := (tile.sub (tile.add (tile.add ok_p ok_q) ok_r) (tile.const Box.two_mem))
  have ok_d := (tile.sub (tile.mul (tile.const Box.two_mem) ok_p) ok_e)
  have ok_f := (tile.sub (tile.mul (tile.const Box.two_mem) ok_q) ok_e)
  have ok_t := (tile.sub (tile.mul (tile.const Box.two_mem) ok_r) ok_e)
  have ok_N := (tile.add (tile.add (tile.mul ok_a ok_d) (tile.mul ok_b ok_f)) (tile.mul ok_c ok_t))
  have ok_M := (tile.div (tile.add (tile.add ok_a ok_b) ok_c) (tile.const Box.two_mem))
  exact ⟨ok_e,⟨ok_p,ok_d,(tile.div (tile.mul ok_a ok_d) ok_N),(tile.div (tile.sub ok_M ok_a) ok_N)⟩,⟨ok_q,ok_f,(tile.div (tile.mul ok_b ok_f) ok_N),(tile.div (tile.sub ok_M ok_b) ok_N)⟩,⟨ok_r,ok_t,(tile.div (tile.mul ok_c ok_t) ok_N),(tile.div (tile.sub ok_M ok_c) ok_N)⟩⟩

def b_slack (l : Box) (m : Box) (u : Box) (v : Box) (w : Box) (K : Box) (eps : Box) (i : BLeg) (j : BLeg) (k : BLeg) : Box :=
  let A : Box := (K-((l*j.s)+(m*k.s)))
  let W : Box := ((((u*u)/i.m)+((v*v)/j.m))+((w*w)/k.m))
  ((eps*((2*A)+eps))/W)

theorem b_slack_mem {l : Box} {_l : ℝ} {m : Box} {_m : ℝ} {u : Box} {_u : ℝ} {v : Box} {_v : ℝ} {w : Box} {_w : ℝ} {K : Box} {_K : ℝ} {eps : Box} {_eps : ℝ} {i : BLeg} {_i : Leg} {j : BLeg} {_j : Leg} {k : BLeg} {_k : Leg}
    (ok_l : Box.mem l _l)
    (ok_m : Box.mem m _m)
    (ok_u : Box.mem u _u)
    (ok_v : Box.mem v _v)
    (ok_w : Box.mem w _w)
    (ok_K : Box.mem K _K)
    (ok_eps : Box.mem eps _eps)
    (ok_i : BLeg.mem i _i)
    (ok_j : BLeg.mem j _j)
    (ok_k : BLeg.mem k _k) :
    Box.mem (b_slack l m u v w K eps i j k) (slack _l _m _u _v _w _K _eps _i _j _k) := by
  have ok_A := (Box.mem.sub ok_K (Box.mem.add (Box.mem.mul ok_l ok_j.s) (Box.mem.mul ok_m ok_k.s)))
  have ok_W := (Box.mem.add (Box.mem.add (Box.mem.div (Box.mem.sq ok_u) ok_i.m) (Box.mem.div (Box.mem.sq ok_v) ok_j.m)) (Box.mem.div (Box.mem.sq ok_w) ok_k.m))
  exact (Box.mem.div (Box.mem.mul ok_eps (Box.mem.add (Box.mem.mul Box.two_mem ok_A) ok_eps)) ok_W)

end Mirror
end Boost.Chord
