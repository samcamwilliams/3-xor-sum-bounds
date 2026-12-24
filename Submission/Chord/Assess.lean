/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Forge
import Submission.Chord.Firm

namespace Boost.Chord
namespace Mirror

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

structure BProngs where
  g : Box
  P : Box
  Q : Box

structure BProngs.mem (d : BProngs) (a : Prongs) : Prop where
  g : Box.mem d.g a.g
  P : Box.mem d.P a.P
  Q : Box.mem d.Q a.Q

def b_high (e : Box) (i : BLeg) (j : BLeg) (u : BTilt) (w : BEdge) : Box :=
  ((j.t*((i.t-e)-w.P))-(u.left*((i.t-e)-(2*w.P))))

theorem b_high_mem {e : Box} {_e : ℝ} {i : BLeg} {_i : Leg} {j : BLeg} {_j : Leg} {u : BTilt} {_u : Tilt} {w : BEdge} {_w : Edge}
    (ok_e : Box.mem e _e)
    (ok_i : BLeg.mem i _i)
    (ok_j : BLeg.mem j _j)
    (ok_u : BTilt.mem u _u)
    (ok_w : BEdge.mem w _w) :
    Box.mem (b_high e i j u w) (high _e _i _j _u _w) := by
  exact (Box.mem.sub (Box.mem.mul ok_j.t (Box.mem.sub (Box.mem.sub ok_i.t ok_e) ok_w.P)) (Box.mem.mul ok_u.left (Box.mem.sub (Box.mem.sub ok_i.t ok_e) (Box.mem.mul Box.two_mem ok_w.P))))

def b_live (e : Box) (i : BLeg) (j : BLeg) (k : BLeg) (z : BProngs) (p : BPlan) : Bool :=
  p.g.pos &&
    (p.h.pos &&
    ((p.g-p.h).pos &&
    (p.da.pos &&
    (p.db.pos &&
    (p.dc.pos &&
    ((j.t-p.dc).pos &&
    ((k.t-p.db).pos &&
    ((j.t-p.da).pos &&
    ((k.f-j.f).nn &&
    ((i.f-k.f).nn &&
    (((((((j.f*j.f)*i.t)*j.t)*k.t)*e)-p.g).pos &&
    (((((p.L0*j.t)*k.t)*(i.f*i.f))-p.g).nn &&
    (((((p.L1*i.t)*k.t)*(j.f*j.f))-p.h).nn &&
    (((((p.L2*i.t)*j.t)*(k.f*k.f))-p.g).nn &&
    (((e+z.P)*(i.t-z.P)).pos &&
    (((e+z.Q)*(k.t-z.Q)).pos &&
    (j.f.pos)))))))))))))))))

theorem b_live_ok {e : Box} {_e : ℝ} {i : BLeg} {_i : Leg} {j : BLeg} {_j : Leg} {k : BLeg} {_k : Leg} {z : BProngs} {_z : Prongs} {p : BPlan} {_p : Plan}
    (ok_e : Box.mem e _e)
    (ok_i : BLeg.mem i _i)
    (ok_j : BLeg.mem j _j)
    (ok_k : BLeg.mem k _k)
    (ok_z : BProngs.mem z _z)
    (ok_p : BPlan.mem p _p)
    (hcheck : (b_live e i j k z p) = true) :
    Live _e _i _j _k _z _p := by
  simp only [b_live, Bool.and_eq_true_iff] at hcheck
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := hcheck
  exact ⟨(Box.mem.positive ok_p.g h0),
    (Box.mem.positive ok_p.h h1),
    (Box.mem.lt ok_p.h ok_p.g h2),
    (Box.mem.positive ok_p.da h3),
    (Box.mem.positive ok_p.db h4),
    (Box.mem.positive ok_p.dc h5),
    (Box.mem.lt ok_p.dc ok_j.t h6),
    (Box.mem.lt ok_p.db ok_k.t h7),
    (Box.mem.lt ok_p.da ok_j.t h8),
    (Box.mem.le ok_j.f ok_k.f h9),
    (Box.mem.le ok_k.f ok_i.f h10),
    (Box.mem.lt ok_p.g (Box.mem.mul (Box.mem.mul (Box.mem.mul (Box.mem.mul (Box.mem.sq ok_j.f) ok_i.t) ok_j.t) ok_k.t) ok_e) h11),
    (Box.mem.le ok_p.g (Box.mem.mul (Box.mem.mul (Box.mem.mul ok_p.L0 ok_j.t) ok_k.t) (Box.mem.sq ok_i.f)) h12),
    (Box.mem.le ok_p.h (Box.mem.mul (Box.mem.mul (Box.mem.mul ok_p.L1 ok_i.t) ok_k.t) (Box.mem.sq ok_j.f)) h13),
    (Box.mem.le ok_p.g (Box.mem.mul (Box.mem.mul (Box.mem.mul ok_p.L2 ok_i.t) ok_j.t) (Box.mem.sq ok_k.f)) h14),
    (Box.mem.positive (Box.mem.mul (Box.mem.add ok_e ok_z.P) (Box.mem.sub ok_i.t ok_z.P)) h15),
    (Box.mem.positive (Box.mem.mul (Box.mem.add ok_e ok_z.Q) (Box.mem.sub ok_k.t ok_z.Q)) h16),
    (Box.mem.positive ok_j.f h17)⟩

def b_sufficient (e : Box) (i : BLeg) (j : BLeg) (k : BLeg) (u : BTilt) (w : BEdge) (top : Box) : Bool :=
  ((i.t-e)-(2*w.P)).nn &&
    (((b_high e i j u w)-(j.t*top)).pos &&
    (w.Y.nn &&
    (w.Z.nn &&
    (((b_slope e i j k u w)-(((b_high e i j u w)*w.Y)+((max (i.t-j.t) 0)*top))).nn &&
    ((u.R-((b_high e i j u w)*w.Z)).nn)))))

theorem b_sufficient_ok {e : Box} {_e : ℝ} {i : BLeg} {_i : Leg} {j : BLeg} {_j : Leg} {k : BLeg} {_k : Leg} {u : BTilt} {_u : Tilt} {w : BEdge} {_w : Edge} {top : Box} {_top : ℝ}
    (ok_e : Box.mem e _e)
    (ok_i : BLeg.mem i _i)
    (ok_j : BLeg.mem j _j)
    (ok_k : BLeg.mem k _k)
    (ok_u : BTilt.mem u _u)
    (ok_w : BEdge.mem w _w)
    (ok_top : Box.mem top _top)
    (hcheck : (b_sufficient e i j k u w top) = true) :
    Sufficient _e _i _j _k _u _w _top := by
  simp only [b_sufficient, Bool.and_eq_true_iff] at hcheck
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hcheck
  exact ⟨(Box.mem.le (Box.mem.mul Box.two_mem ok_w.P) (Box.mem.sub ok_i.t ok_e) h0),
    (Box.mem.lt (Box.mem.mul ok_j.t ok_top) (b_high_mem ok_e ok_i ok_j ok_u ok_w) h1),
    (Box.mem.nonneg ok_w.Y h2),
    (Box.mem.nonneg ok_w.Z h3),
    (Box.mem.le (Box.mem.add (Box.mem.mul (b_high_mem ok_e ok_i ok_j ok_u ok_w) ok_w.Y) (Box.mem.mul (Box.mem.maximum (Box.mem.sub ok_i.t ok_j.t) Box.zero_mem) ok_top)) (b_slope_mem ok_e ok_i ok_j ok_k ok_u ok_w) h4),
    (Box.mem.le (Box.mem.mul (b_high_mem ok_e ok_i ok_j ok_u ok_w) ok_w.Z) ok_u.R h5)⟩

end Mirror
end Boost.Chord
