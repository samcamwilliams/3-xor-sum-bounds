/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Mirror

namespace Boost.Chord
namespace Mirror

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def j_spine (pad : Pad) (e : Jet) (i : JLeg) (j : JLeg) (k : JLeg) : Jet :=
  (Jet.sub pad (Jet.mul pad i.s i.s) (Jet.div pad (Jet.mul pad (Jet.mul pad e i.t) (Jet.mul pad (Jet.add pad j.t k.t) (Jet.add pad j.t k.t))) (Jet.mul pad (Jet.mul pad (Jet.const 4) j.t) k.t)))

theorem j_spine_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {e : Jet} {_e : ℝ} {i : JLeg} {_i : Leg} {j : JLeg} {_j : Leg} {k : JLeg} {_k : Leg}
    (ok_e : Jet.mem X Y e _e)
    (ok_i : JLeg.mem X Y i _i)
    (ok_j : JLeg.mem X Y j _j)
    (ok_k : JLeg.mem X Y k _k) :
    Jet.mem X Y (j_spine pad e i j k) (spine _e _i _j _k) := by
  exact (tile.sub (tile.sq ok_i.s) (tile.div (tile.mul (tile.mul ok_e ok_i.t) (tile.sq (tile.add ok_j.t ok_k.t))) (tile.mul (tile.mul (tile.const Box.four_mem) ok_j.t) ok_k.t)))

def j_norm (pad : Pad) (e : Jet) (i : JLeg) (j : JLeg) (k : JLeg) : Jet :=
  let p : Jet := (j_spine pad e i j k)
  let q : Jet := (j_spine pad e j k i)
  let r : Jet := (j_spine pad e k i j)
  (Jet.add pad (Jet.add pad (Jet.add pad (Jet.mul pad (Jet.mul pad j.m j.m) r) (Jet.mul pad (Jet.mul pad k.m k.m) q)) (Jet.mul pad (Jet.mul pad j.m k.m) (Jet.sub pad (Jet.add pad q r) p))) (Jet.div pad (Jet.mul pad (Jet.mul pad e j.t) k.t) (Jet.mul pad (Jet.const 4) i.t)))

theorem j_norm_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {e : Jet} {_e : ℝ} {i : JLeg} {_i : Leg} {j : JLeg} {_j : Leg} {k : JLeg} {_k : Leg}
    (ok_e : Jet.mem X Y e _e)
    (ok_i : JLeg.mem X Y i _i)
    (ok_j : JLeg.mem X Y j _j)
    (ok_k : JLeg.mem X Y k _k) :
    Jet.mem X Y (j_norm pad e i j k) (norm _e _i _j _k) := by
  have ok_p := (j_spine_mem tile ok_e ok_i ok_j ok_k)
  have ok_q := (j_spine_mem tile ok_e ok_j ok_k ok_i)
  have ok_r := (j_spine_mem tile ok_e ok_k ok_i ok_j)
  exact (tile.add (tile.add (tile.add (tile.mul (tile.sq ok_j.m) ok_r) (tile.mul (tile.sq ok_k.m) ok_q)) (tile.mul (tile.mul ok_j.m ok_k.m) (tile.sub (tile.add ok_q ok_r) ok_p))) (tile.div (tile.mul (tile.mul ok_e ok_j.t) ok_k.t) (tile.mul (tile.const Box.four_mem) ok_i.t)))

def j_area (pad : Pad) (e : Jet) (i : JLeg) (j : JLeg) (k : JLeg) : Jet :=
  let p : Jet := (j_spine pad e i j k)
  let q : Jet := (j_spine pad e j k i)
  let r : Jet := (j_spine pad e k i j)
  (Jet.sub pad (Jet.mul pad p q) (Jet.div pad (Jet.mul pad (Jet.sub pad (Jet.add pad p q) r) (Jet.sub pad (Jet.add pad p q) r)) (Jet.const 4)))

theorem j_area_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {e : Jet} {_e : ℝ} {i : JLeg} {_i : Leg} {j : JLeg} {_j : Leg} {k : JLeg} {_k : Leg}
    (ok_e : Jet.mem X Y e _e)
    (ok_i : JLeg.mem X Y i _i)
    (ok_j : JLeg.mem X Y j _j)
    (ok_k : JLeg.mem X Y k _k) :
    Jet.mem X Y (j_area pad e i j k) (area _e _i _j _k) := by
  have ok_p := (j_spine_mem tile ok_e ok_i ok_j ok_k)
  have ok_q := (j_spine_mem tile ok_e ok_j ok_k ok_i)
  have ok_r := (j_spine_mem tile ok_e ok_k ok_i ok_j)
  exact (tile.sub (tile.mul ok_p ok_q) (tile.div (tile.sq (tile.sub (tile.add ok_p ok_q) ok_r)) (tile.const Box.four_mem)))

def j_vol (pad : Pad) (e : Jet) (i : JLeg) (j : JLeg) (k : JLeg) : Jet :=
  (Jet.mul pad (Jet.mul pad (Jet.mul pad (Jet.mul pad (Jet.mul pad e i.t) j.t) k.t) (Jet.mul pad i.f i.f)) (j_area pad e i j k))

theorem j_vol_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {e : Jet} {_e : ℝ} {i : JLeg} {_i : Leg} {j : JLeg} {_j : Leg} {k : JLeg} {_k : Leg}
    (ok_e : Jet.mem X Y e _e)
    (ok_i : JLeg.mem X Y i _i)
    (ok_j : JLeg.mem X Y j _j)
    (ok_k : JLeg.mem X Y k _k) :
    Jet.mem X Y (j_vol pad e i j k) (vol _e _i _j _k) := by
  exact (tile.mul (tile.mul (tile.mul (tile.mul (tile.mul ok_e ok_i.t) ok_j.t) ok_k.t) (tile.sq ok_i.f)) (j_area_mem tile ok_e ok_i ok_j ok_k))

def j_groundR (pad : Pad) (e : Jet) (i : JLeg) (j : JLeg) (k : JLeg) : JTriple :=
  ⟨(j_norm pad e i j k),(j_norm pad e j k i),(j_norm pad e k i j)⟩

theorem j_groundR_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {e : Jet} {_e : ℝ} {i : JLeg} {_i : Leg} {j : JLeg} {_j : Leg} {k : JLeg} {_k : Leg}
    (ok_e : Jet.mem X Y e _e)
    (ok_i : JLeg.mem X Y i _i)
    (ok_j : JLeg.mem X Y j _j)
    (ok_k : JLeg.mem X Y k _k) :
    JTriple.mem X Y (j_groundR pad e i j k) (groundR _e _i _j _k) := by
  exact ⟨(j_norm_mem tile ok_e ok_i ok_j ok_k),(j_norm_mem tile ok_e ok_j ok_k ok_i),(j_norm_mem tile ok_e ok_k ok_i ok_j)⟩

def j_groundA (pad : Pad) (e : Jet) (P : Jet) (i : JLeg) (j : JLeg) (k : JLeg) (r : JTriple) : JTriple :=
  ⟨(Jet.div pad (Jet.sub pad (Jet.add pad r.y r.z) (Jet.mul pad (Jet.sub pad (Jet.sub pad i.s e) P) (Jet.sub pad (Jet.sub pad i.s e) P))) (Jet.const 2)),(Jet.div pad (Jet.sub pad (Jet.add pad r.z r.x) (Jet.mul pad j.s j.s)) (Jet.const 2)),(Jet.div pad (Jet.sub pad (Jet.add pad r.x r.y) (Jet.mul pad k.s k.s)) (Jet.const 2))⟩

theorem j_groundA_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {e : Jet} {_e : ℝ} {P : Jet} {_P : ℝ} {i : JLeg} {_i : Leg} {j : JLeg} {_j : Leg} {k : JLeg} {_k : Leg} {r : JTriple} {_r : Triple}
    (ok_e : Jet.mem X Y e _e)
    (ok_P : Jet.mem X Y P _P)
    (ok_i : JLeg.mem X Y i _i)
    (ok_j : JLeg.mem X Y j _j)
    (ok_k : JLeg.mem X Y k _k)
    (ok_r : JTriple.mem X Y r _r) :
    JTriple.mem X Y (j_groundA pad e P i j k r) (groundA _e _P _i _j _k _r) := by
  exact ⟨(tile.div (tile.sub (tile.add ok_r.y ok_r.z) (tile.sq (tile.sub (tile.sub ok_i.s ok_e) ok_P))) (tile.const Box.two_mem)),(tile.div (tile.sub (tile.add ok_r.z ok_r.x) (tile.sq ok_j.s)) (tile.const Box.two_mem)),(tile.div (tile.sub (tile.add ok_r.x ok_r.y) (tile.sq ok_k.s)) (tile.const Box.two_mem))⟩

def j_baseD (pad : Pad) (e : Jet) (P : Jet) (i : JLeg) (j : JLeg) (k : JLeg) (r : JTriple) (a : JTriple) : Jet :=
  let gap : Jet := (Jet.mul pad (Jet.sub pad (Jet.sub pad i.s e) (Jet.div pad P (Jet.const 2))) P)
  (Jet.add pad (j_vol pad e i j k) (Jet.mul pad gap (Jet.add pad (Jet.mul pad (Jet.const 2) (j_cofOff pad r a).x) (Jet.mul pad r.x gap))))

theorem j_baseD_mem {pad : Pad} {X Y : ℝ} (tile : Tile pad X Y) {e : Jet} {_e : ℝ} {P : Jet} {_P : ℝ} {i : JLeg} {_i : Leg} {j : JLeg} {_j : Leg} {k : JLeg} {_k : Leg} {r : JTriple} {_r : Triple} {a : JTriple} {_a : Triple}
    (ok_e : Jet.mem X Y e _e)
    (ok_P : Jet.mem X Y P _P)
    (ok_i : JLeg.mem X Y i _i)
    (ok_j : JLeg.mem X Y j _j)
    (ok_k : JLeg.mem X Y k _k)
    (ok_r : JTriple.mem X Y r _r)
    (ok_a : JTriple.mem X Y a _a) :
    Jet.mem X Y (j_baseD pad e P i j k r a) (baseD _e _P _i _j _k _r _a) := by
  have ok_gap := (tile.mul (tile.sub (tile.sub ok_i.s ok_e) (tile.div ok_P (tile.const Box.two_mem))) ok_P)
  exact (tile.add (j_vol_mem tile ok_e ok_i ok_j ok_k) (tile.mul ok_gap (tile.add (tile.mul (tile.const Box.two_mem) (j_cofOff_mem tile ok_r ok_a).x) (tile.mul ok_r.x ok_gap))))

def b_nu (h : Box) (x : Box) : Box :=
  (((1+(x/h))+((x/h)*(x/h)))/((10*x)*x))

theorem b_nu_mem {h : Box} {_h : ℝ} {x : Box} {_x : ℝ}
    (ok_h : Box.mem h _h)
    (ok_x : Box.mem x _x) :
    Box.mem (b_nu h x) (nu _h _x) := by
  exact (Box.mem.div (Box.mem.add (Box.mem.add Box.one_mem (Box.mem.div ok_x ok_h)) (Box.mem.mul (Box.mem.div ok_x ok_h) (Box.mem.div ok_x ok_h))) (Box.mem.mul (Box.mem.mul Box.ten_mem ok_x) ok_x))

def b_mu (h : Box) (x : Box) (y : Box) : Box :=
  ((((1+(x/h))+(y/h))+((2*(x/h))*(y/h)))/((10*x)*y))

theorem b_mu_mem {h : Box} {_h : ℝ} {x : Box} {_x : ℝ} {y : Box} {_y : ℝ}
    (ok_h : Box.mem h _h)
    (ok_x : Box.mem x _x)
    (ok_y : Box.mem y _y) :
    Box.mem (b_mu h x y) (mu _h _x _y) := by
  exact (Box.mem.div (Box.mem.add (Box.mem.add (Box.mem.add Box.one_mem (Box.mem.div ok_x ok_h)) (Box.mem.div ok_y ok_h)) (Box.mem.mul (Box.mem.mul Box.two_mem (Box.mem.div ok_x ok_h)) (Box.mem.div ok_y ok_h))) (Box.mem.mul (Box.mem.mul Box.ten_mem ok_x) ok_y))

def b_bulb (h : BTriple) : Box :=
  ((h.x*h.y)*h.z)

theorem b_bulb_mem {h : BTriple} {_h : Triple}
    (ok_h : BTriple.mem h _h) :
    Box.mem (b_bulb h) (bulb _h) := by
  exact (Box.mem.mul (Box.mem.mul ok_h.x ok_h.y) ok_h.z)

def b_lights (h : BTriple) : BTriple :=
  ⟨(b_nu (b_Triple_sum h) h.x),(b_nu (b_Triple_sum h) h.y),(b_nu (b_Triple_sum h) h.z)⟩

theorem b_lights_mem {h : BTriple} {_h : Triple}
    (ok_h : BTriple.mem h _h) :
    BTriple.mem (b_lights h) (lights _h) := by
  exact ⟨(b_nu_mem (b_Triple_sum_mem ok_h) ok_h.x),(b_nu_mem (b_Triple_sum_mem ok_h) ok_h.y),(b_nu_mem (b_Triple_sum_mem ok_h) ok_h.z)⟩

def b_sparks (h : BTriple) : BTriple :=
  ⟨(b_mu (b_Triple_sum h) h.y h.z),(b_mu (b_Triple_sum h) h.x h.z),(b_mu (b_Triple_sum h) h.x h.y)⟩

theorem b_sparks_mem {h : BTriple} {_h : Triple}
    (ok_h : BTriple.mem h _h) :
    BTriple.mem (b_sparks h) (sparks _h) := by
  exact ⟨(b_mu_mem (b_Triple_sum_mem ok_h) ok_h.y ok_h.z),(b_mu_mem (b_Triple_sum_mem ok_h) ok_h.x ok_h.z),(b_mu_mem (b_Triple_sum_mem ok_h) ok_h.x ok_h.y)⟩

def b_trend (f : Box) (la : Box) (eta : Box) (tk : Box) (u : BTriple) : BTrend :=
  ⟨f,(u.x*la),((u.z/2)-((u.x*la)/tk)),((u.y*eta)-(u.x*la))⟩

theorem b_trend_mem {f : Box} {_f : ℝ} {la : Box} {_la : ℝ} {eta : Box} {_eta : ℝ} {tk : Box} {_tk : ℝ} {u : BTriple} {_u : Triple}
    (ok_f : Box.mem f _f)
    (ok_la : Box.mem la _la)
    (ok_eta : Box.mem eta _eta)
    (ok_tk : Box.mem tk _tk)
    (ok_u : BTriple.mem u _u) :
    BTrend.mem (b_trend f la eta tk u) (trend _f _la _eta _tk _u) := by
  exact ⟨ok_f,(Box.mem.mul ok_u.x ok_la),(Box.mem.sub (Box.mem.div ok_u.z Box.two_mem) (Box.mem.div (Box.mem.mul ok_u.x ok_la) ok_tk)),(Box.mem.sub (Box.mem.mul ok_u.y ok_eta) (Box.mem.mul ok_u.x ok_la))⟩

def b_Trend_eval (a : BTrend) (gap : Box) (E : Box) (b : Box) : Box :=
  (((a.ref-(a.dv*gap))+(a.de*E))+(a.db*b))

theorem b_Trend_eval_mem {a : BTrend} {_a : Trend} {gap : Box} {_gap : ℝ} {E : Box} {_E : ℝ} {b : Box} {_b : ℝ}
    (ok_a : BTrend.mem a _a)
    (ok_gap : Box.mem gap _gap)
    (ok_E : Box.mem E _E)
    (ok_b : Box.mem b _b) :
    Box.mem (b_Trend_eval a gap E b) (Trend.eval _a _gap _E _b) := by
  exact (Box.mem.add (Box.mem.add (Box.mem.sub ok_a.ref (Box.mem.mul ok_a.dv ok_gap)) (Box.mem.mul ok_a.de ok_E)) (Box.mem.mul ok_a.db ok_b))

def b_lam (si : Box) (e : Box) (P : Box) (v : Box) (E : Box) (tk : Box) (b : Box) : Box :=
  (((si-e)-P)+((((P-v)+(E/tk))+b)/2))

theorem b_lam_mem {si : Box} {_si : ℝ} {e : Box} {_e : ℝ} {P : Box} {_P : ℝ} {v : Box} {_v : ℝ} {E : Box} {_E : ℝ} {tk : Box} {_tk : ℝ} {b : Box} {_b : ℝ}
    (ok_si : Box.mem si _si)
    (ok_e : Box.mem e _e)
    (ok_P : Box.mem P _P)
    (ok_v : Box.mem v _v)
    (ok_E : Box.mem E _E)
    (ok_tk : Box.mem tk _tk)
    (ok_b : Box.mem b _b) :
    Box.mem (b_lam si e P v E tk b) (lam _si _e _P _v _E _tk _b) := by
  exact (Box.mem.add (Box.mem.sub (Box.mem.sub ok_si ok_e) ok_P) (Box.mem.div (Box.mem.add (Box.mem.add (Box.mem.sub ok_P ok_v) (Box.mem.div ok_E ok_tk)) ok_b) Box.two_mem))

def b_turn (la : Box) (eta : Box) (tk : Box) (P : Box) (v : Box) (E : Box) (b : Box) : BTriple :=
  ⟨((0-la)*(((P-v)+(E/tk))+b)),(eta*b),(E/2)⟩

theorem b_turn_mem {la : Box} {_la : ℝ} {eta : Box} {_eta : ℝ} {tk : Box} {_tk : ℝ} {P : Box} {_P : ℝ} {v : Box} {_v : ℝ} {E : Box} {_E : ℝ} {b : Box} {_b : ℝ}
    (ok_la : Box.mem la _la)
    (ok_eta : Box.mem eta _eta)
    (ok_tk : Box.mem tk _tk)
    (ok_P : Box.mem P _P)
    (ok_v : Box.mem v _v)
    (ok_E : Box.mem E _E)
    (ok_b : Box.mem b _b) :
    BTriple.mem (b_turn la eta tk P v E b) (turn _la _eta _tk _P _v _E _b) := by
  exact ⟨(Box.mem.mul (neg_mem ok_la) (Box.mem.add (Box.mem.add (Box.mem.sub ok_P ok_v) (Box.mem.div ok_E ok_tk)) ok_b)),(Box.mem.mul ok_eta ok_b),(Box.mem.div ok_E Box.two_mem)⟩

def b_capPi := point 314159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808652 / point (10^110)

theorem b_capPi_mem : b_capPi.mem capPi := by
  have h := (Box.numeral 314159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808652).div (Box.numeral (10^110))
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

def b_shines (l : BLamp) : Bool :=
  l.xyz.x.pos &&
    (l.xyz.y.pos &&
    (l.xyz.z.pos &&
    (l.c.pos &&
    ((l.H-(((6*b_capPi)*(b_Triple_sum l.xyz))*(b_bulb l.xyz))).nn))))

theorem b_shines_ok {l : BLamp} {_l : Lamp}
    (ok_l : BLamp.mem l _l)
    (hcheck : (b_shines l) = true) :
    _l.shines := by
  simp only [b_shines, Bool.and_eq_true_iff] at hcheck
  obtain ⟨h0,h1,h2,h3,h4⟩ := hcheck
  exact ⟨(Box.mem.positive ok_l.xyz.x h0),
    (Box.mem.positive ok_l.xyz.y h1),
    (Box.mem.positive ok_l.xyz.z h2),
    (Box.mem.positive ok_l.c h3),
    (Box.mem.le (Box.mem.mul (Box.mem.mul (Box.mem.mul Box.six_mem b_capPi_mem) (b_Triple_sum_mem ok_l.xyz)) (b_bulb_mem ok_l.xyz)) ok_l.H h4)⟩

def b_screen (D : BTrend) (S : BTrend) (c : Box) (H : Box) (b : Box) (E : Box) (v : Box) (w : BEdge) : Bool :=
  let base : Box := ((((3*c)*D.ref)-((c*c)*c))-((H*w.P)*(S.ref*S.ref)))
  let rest : Box := ((H*(v-(w.K*E)))*(S.ref+(b_Trend_eval S (w.P-v) E b)))
  let gain : Box := (((H*(S.ref*S.ref))+(rest*S.dv))-((3*c)*D.dv))
  let eCoef : Box := (((((3*c)*D.de)+(w.Z*gain))+((H*w.K)*(S.ref*S.ref)))-(rest*S.de))
  let bCoef : Box := ((((3*c)*D.db)+(w.Y*gain))-(rest*S.db))
  gain.nn &&
    (((base+(eCoef*E))+(bCoef*b)).pos)

theorem b_screen_ok {D : BTrend} {_D : Trend} {S : BTrend} {_S : Trend} {c : Box} {_c : ℝ} {H : Box} {_H : ℝ} {b : Box} {_b : ℝ} {E : Box} {_E : ℝ} {v : Box} {_v : ℝ} {w : BEdge} {_w : Edge}
    (ok_D : BTrend.mem D _D)
    (ok_S : BTrend.mem S _S)
    (ok_c : Box.mem c _c)
    (ok_H : Box.mem H _H)
    (ok_b : Box.mem b _b)
    (ok_E : Box.mem E _E)
    (ok_v : Box.mem v _v)
    (ok_w : BEdge.mem w _w)
    (hcheck : (b_screen D S c H b E v w) = true) :
    screen _D _S _c _H _b _E _v _w := by
  simp only [b_screen, Bool.and_eq_true_iff] at hcheck
  obtain ⟨h0,h1⟩ := hcheck
  have ok_base := (Box.mem.sub (Box.mem.sub (Box.mem.mul (Box.mem.mul Box.three_mem ok_c) ok_D.ref) (Box.mem.cube ok_c)) (Box.mem.mul (Box.mem.mul ok_H ok_w.P) (Box.mem.sq ok_S.ref)))
  have ok_rest := (Box.mem.mul (Box.mem.mul ok_H (Box.mem.sub ok_v (Box.mem.mul ok_w.K ok_E))) (Box.mem.add ok_S.ref (b_Trend_eval_mem ok_S (Box.mem.sub ok_w.P ok_v) ok_E ok_b)))
  have ok_gain := (Box.mem.sub (Box.mem.add (Box.mem.mul ok_H (Box.mem.sq ok_S.ref)) (Box.mem.mul ok_rest ok_S.dv)) (Box.mem.mul (Box.mem.mul Box.three_mem ok_c) ok_D.dv))
  have ok_eCoef := (Box.mem.sub (Box.mem.add (Box.mem.add (Box.mem.mul (Box.mem.mul Box.three_mem ok_c) ok_D.de) (Box.mem.mul ok_w.Z ok_gain)) (Box.mem.mul (Box.mem.mul ok_H ok_w.K) (Box.mem.sq ok_S.ref))) (Box.mem.mul ok_rest ok_S.de))
  have ok_bCoef := (Box.mem.sub (Box.mem.add (Box.mem.mul (Box.mem.mul Box.three_mem ok_c) ok_D.db) (Box.mem.mul ok_w.Y ok_gain)) (Box.mem.mul ok_rest ok_S.db))
  exact ⟨(Box.mem.nonneg ok_gain h0),
    (Box.mem.positive (Box.mem.add (Box.mem.add ok_base (Box.mem.mul ok_eCoef ok_E)) (Box.mem.mul ok_bCoef ok_b)) h1)⟩

end Mirror
end Boost.Chord
