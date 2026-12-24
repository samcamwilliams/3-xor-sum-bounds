/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Mixture

namespace Boost.Chord
namespace Mirror

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def b_ground (e : Box) (k : BLeg) (u : BTilt) : Box :=
  (e-(u.L/k.t))

theorem b_ground_mem {e : Box} {_e : ℝ} {k : BLeg} {_k : Leg} {u : BTilt} {_u : Tilt}
    (ok_e : Box.mem e _e)
    (ok_k : BLeg.mem k _k)
    (ok_u : BTilt.mem u _u) :
    Box.mem (b_ground e k u) (ground _e _k _u) := by
  exact (Box.mem.sub ok_e (Box.mem.div ok_u.L ok_k.t))

def b_debt (e : Box) (i : BLeg) (u : BTilt) : Box :=
  (u.M+((u.left*e)*i.t))

theorem b_debt_mem {e : Box} {_e : ℝ} {i : BLeg} {_i : Leg} {u : BTilt} {_u : Tilt}
    (ok_e : Box.mem e _e)
    (ok_i : BLeg.mem i _i)
    (ok_u : BTilt.mem u _u) :
    Box.mem (b_debt e i u) (debt _e _i _u) := by
  exact (Box.mem.add ok_u.M (Box.mem.mul (Box.mem.mul ok_u.left ok_e) ok_i.t))

def b_fence (e : Box) (i : BLeg) (j : BLeg) (u : BTilt) (w : BEdge) : Box :=
  ((((i.t*j.t)-(j.t*(e+w.P)))-(u.left*(i.t-e)))-((max (i.t-j.t) 0)*w.B))

theorem b_fence_mem {e : Box} {_e : ℝ} {i : BLeg} {_i : Leg} {j : BLeg} {_j : Leg} {u : BTilt} {_u : Tilt} {w : BEdge} {_w : Edge}
    (ok_e : Box.mem e _e)
    (ok_i : BLeg.mem i _i)
    (ok_j : BLeg.mem j _j)
    (ok_u : BTilt.mem u _u)
    (ok_w : BEdge.mem w _w) :
    Box.mem (b_fence e i j u w) (fence _e _i _j _u _w) := by
  exact (Box.mem.sub (Box.mem.sub (Box.mem.sub (Box.mem.mul ok_i.t ok_j.t) (Box.mem.mul ok_j.t (Box.mem.add ok_e ok_w.P))) (Box.mem.mul ok_u.left (Box.mem.sub ok_i.t ok_e))) (Box.mem.mul (Box.mem.maximum (Box.mem.sub ok_i.t ok_j.t) Box.zero_mem) ok_w.B))

def b_slope (e : Box) (i : BLeg) (j : BLeg) (k : BLeg) (u : BTilt) (w : BEdge) : Box :=
  (((i.t+j.t)*((b_ground e k u)-w.B))-((2*u.right)*j.s))

theorem b_slope_mem {e : Box} {_e : ℝ} {i : BLeg} {_i : Leg} {j : BLeg} {_j : Leg} {k : BLeg} {_k : Leg} {u : BTilt} {_u : Tilt} {w : BEdge} {_w : Edge}
    (ok_e : Box.mem e _e)
    (ok_i : BLeg.mem i _i)
    (ok_j : BLeg.mem j _j)
    (ok_k : BLeg.mem k _k)
    (ok_u : BTilt.mem u _u)
    (ok_w : BEdge.mem w _w) :
    Box.mem (b_slope e i j k u w) (slope _e _i _j _k _u _w) := by
  exact (Box.mem.sub (Box.mem.mul (Box.mem.add ok_i.t ok_j.t) (Box.mem.sub (b_ground_mem ok_e ok_k ok_u) ok_w.B)) (Box.mem.mul (Box.mem.mul Box.two_mem ok_u.right) ok_j.s))

def b_fit (e : Box) (i : BLeg) (j : BLeg) (k : BLeg) (p : BPlan) : Bool :=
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
    (((((p.da*i.f)+(p.dc*k.f))*((((j.f*i.t)*k.t)*e)-((p.h+((p.g-p.h)*((j.f/k.f)*(j.f/k.f))))/(j.f*j.t))))-(2*(p.g-p.h))).nn &&
    ((((((k.f*i.t)*j.t)*e)-((p.g*k.f)/((j.f*j.f)*k.t)))-(2*p.sec)).nn &&
    (((p.M*j.m)-(2*((p.h/j.f)-(p.db*p.sec)))).nn &&
    (((((p.L0*j.t)*k.t)*(i.f*i.f))-p.g).nn &&
    (((((p.L1*i.t)*k.t)*(j.f*j.f))-p.h).nn &&
    (((((p.L2*i.t)*j.t)*(k.f*k.f))-p.g).nn)))))))))))))))))

theorem b_fit_ok {e : Box} {_e : ℝ} {i : BLeg} {_i : Leg} {j : BLeg} {_j : Leg} {k : BLeg} {_k : Leg} {p : BPlan} {_p : Plan}
    (ok_e : Box.mem e _e)
    (ok_i : BLeg.mem i _i)
    (ok_j : BLeg.mem j _j)
    (ok_k : BLeg.mem k _k)
    (ok_p : BPlan.mem p _p)
    (hcheck : (b_fit e i j k p) = true) :
    Fit _e _i _j _k _p := by
  simp only [b_fit, Bool.and_eq_true_iff] at hcheck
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
    (Box.mem.le (Box.mem.mul Box.two_mem (Box.mem.sub ok_p.g ok_p.h)) (Box.mem.mul (Box.mem.add (Box.mem.mul ok_p.da ok_i.f) (Box.mem.mul ok_p.dc ok_k.f)) (Box.mem.sub (Box.mem.mul (Box.mem.mul (Box.mem.mul ok_j.f ok_i.t) ok_k.t) ok_e) (Box.mem.div (Box.mem.add ok_p.h (Box.mem.mul (Box.mem.sub ok_p.g ok_p.h) (Box.mem.sq (Box.mem.div ok_j.f ok_k.f)))) (Box.mem.mul ok_j.f ok_j.t)))) h12),
    (Box.mem.le (Box.mem.mul Box.two_mem ok_p.sec) (Box.mem.sub (Box.mem.mul (Box.mem.mul (Box.mem.mul ok_k.f ok_i.t) ok_j.t) ok_e) (Box.mem.div (Box.mem.mul ok_p.g ok_k.f) (Box.mem.mul (Box.mem.sq ok_j.f) ok_k.t))) h13),
    (Box.mem.le (Box.mem.mul Box.two_mem (Box.mem.sub (Box.mem.div ok_p.h ok_j.f) (Box.mem.mul ok_p.db ok_p.sec))) (Box.mem.mul ok_p.M ok_j.m) h14),
    (Box.mem.le ok_p.g (Box.mem.mul (Box.mem.mul (Box.mem.mul ok_p.L0 ok_j.t) ok_k.t) (Box.mem.sq ok_i.f)) h15),
    (Box.mem.le ok_p.h (Box.mem.mul (Box.mem.mul (Box.mem.mul ok_p.L1 ok_i.t) ok_k.t) (Box.mem.sq ok_j.f)) h16),
    (Box.mem.le ok_p.g (Box.mem.mul (Box.mem.mul (Box.mem.mul ok_p.L2 ok_i.t) ok_j.t) (Box.mem.sq ok_k.f)) h17)⟩

def b_bound (e : Box) (i j k : BLeg) (u : BTilt) (w : BEdge) :=
  if u.ordered then
    (((i.t+j.t)*(b_ground e k u/2-w.B)-2*u.right*j.s).nn &&
    (b_slope e i j k u w*w.B-b_debt e i u).nn)
  else u.right.nn && (0-u.right).nn && u.M.nn && (0-u.M).nn &&
    ((i.t+j.t)*w.B-2*u.left*i.s).nn

theorem b_bound_ok {e : Box} {_e : ℝ} {i : BLeg} {_i : Leg} {j : BLeg} {_j : Leg}
    {k : BLeg} {_k : Leg} {u : BTilt} {_u : Tilt} {w : BEdge} {_w : Edge}
    (he : e.mem _e) (hi : i.mem _i) (hj : j.mem _j) (hk : k.mem _k)
    (hu : u.mem _u) (hw : w.mem _w) (h : b_bound e i j k u w = true) :
    if _u.ordered then
      2*_u.right*_j.s ≤ (_i.t+_j.t)*(ground _e _k _u/2-_w.B) ∧
      debt _e _i _u ≤ slope _e _i _j _k _u _w*_w.B
    else _u.right = 0 ∧ _u.M = 0 ∧ 2*_u.left*_i.s ≤ (_i.t+_j.t)*_w.B := by
    have hsum := hi.t.add hj.t
    rw [← hu.ordered]
    unfold b_bound at h
    split_ifs at h ⊢ with hs
    · rw [Bool.and_eq_true_iff] at h
      exact ⟨((Box.two_mem.mul hu.right).mul hj.s).le (hsum.mul
        (((b_ground_mem he hk hu).div Box.two_mem).sub hw.B)) h.1,
        (b_debt_mem he hi hu).le ((b_slope_mem he hi hj hk hu hw).mul hw.B) h.2⟩
    · simp only [Bool.and_eq_true_iff] at h
      exact ⟨le_antisymm (hu.right.le Box.zero_mem h.1.1.1.2) (hu.right.nonneg h.1.1.1.1),
        le_antisymm (hu.M.le Box.zero_mem h.1.2) (hu.M.nonneg h.1.1.2),
        ((Box.two_mem.mul hu.left).mul hi.s).le (hsum.mul hw.B) h.2⟩

def b_guard (e : Box) (i : BLeg) (j : BLeg) (k : BLeg) (u : BTilt) (w : BEdge) (C : Box) : Bool :=
  b_bound e i j k u w && (
  u.left.nn &&
    (u.right.nn &&
    ((j.t-u.left).pos &&
    ((i.t-u.right).pos &&
    ((i.t-e).nn &&
    (u.R.nn &&
    (C.pos &&
    (((C*((j.t-u.left)*i.s))-(((i.t*j.t)*e)+u.M)).nn &&
    (((C*((i.t-u.right)*j.s))-(((i.t*j.t)*e)+u.M)).nn &&
    (((i.t*j.t)-(((max i.t j.t)*C)+(u.left*(i.t-e)))).pos &&
    (w.K.nn &&
    (((2*k.s)-(u.L/k.s)).pos &&
    ((((1/k.t)-(1/((2*k.s)-(u.L/k.s))))-w.K).nn &&
    ((b_ground e k u).pos &&
    (w.B.pos &&
    (w.P.pos &&
    (w.Y.nn &&
    (w.Z.nn &&
    (((b_fence e i j u w)-(j.t*(C-(b_ground e k u)))).pos &&
    ((((b_fence e i j u w)*w.P)-(b_debt e i u)).nn &&
    (((b_slope e i j k u w)-((b_fence e i j u w)*w.Y)).nn &&
    ((u.R-((b_fence e i j u w)*w.Z)).nn))))))))))))))))))))))

theorem b_guard_ok {e : Box} {_e : ℝ} {i : BLeg} {_i : Leg} {j : BLeg} {_j : Leg} {k : BLeg} {_k : Leg} {u : BTilt} {_u : Tilt} {w : BEdge} {_w : Edge} {C : Box} {_C : ℝ}
    (ok_e : Box.mem e _e)
    (ok_i : BLeg.mem i _i)
    (ok_j : BLeg.mem j _j)
    (ok_k : BLeg.mem k _k)
    (ok_u : BTilt.mem u _u)
    (ok_w : BEdge.mem w _w)
    (ok_C : Box.mem C _C)
    (hcheck : (b_guard e i j k u w C) = true) :
    Guard _e _i _j _k _u _w _C := by
  unfold b_guard at hcheck
  rw [Bool.and_eq_true_iff] at hcheck
  have bound := b_bound_ok ok_e ok_i ok_j ok_k ok_u ok_w hcheck.1
  have hcheck := hcheck.2
  simp only [Bool.and_eq_true_iff] at hcheck
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21⟩ := hcheck
  exact ⟨(Box.mem.nonneg ok_u.left h0),
    (Box.mem.nonneg ok_u.right h1),
    (Box.mem.lt ok_u.left ok_j.t h2),
    (Box.mem.lt ok_u.right ok_i.t h3),
    (Box.mem.le ok_e ok_i.t h4),
    (Box.mem.nonneg ok_u.R h5),
    (Box.mem.positive ok_C h6),
    (Box.mem.le (Box.mem.add (Box.mem.mul (Box.mem.mul ok_i.t ok_j.t) ok_e) ok_u.M) (Box.mem.mul ok_C (Box.mem.mul (Box.mem.sub ok_j.t ok_u.left) ok_i.s)) h7),
    (Box.mem.le (Box.mem.add (Box.mem.mul (Box.mem.mul ok_i.t ok_j.t) ok_e) ok_u.M) (Box.mem.mul ok_C (Box.mem.mul (Box.mem.sub ok_i.t ok_u.right) ok_j.s)) h8),
    (Box.mem.lt (Box.mem.add (Box.mem.mul (Box.mem.maximum ok_i.t ok_j.t) ok_C) (Box.mem.mul ok_u.left (Box.mem.sub ok_i.t ok_e))) (Box.mem.mul ok_i.t ok_j.t) h9),
    (Box.mem.nonneg ok_w.K h10),
    (Box.mem.positive (Box.mem.sub (Box.mem.mul Box.two_mem ok_k.s) (Box.mem.div ok_u.L ok_k.s)) h11),
    (Box.mem.le ok_w.K (Box.mem.sub (Box.mem.div Box.one_mem ok_k.t) (Box.mem.div Box.one_mem (Box.mem.sub (Box.mem.mul Box.two_mem ok_k.s) (Box.mem.div ok_u.L ok_k.s)))) h12),
    (Box.mem.positive (b_ground_mem ok_e ok_k ok_u) h13),
    (Box.mem.positive ok_w.B h14),
    bound,
    (Box.mem.positive ok_w.P h15),
    (Box.mem.nonneg ok_w.Y h16),
    (Box.mem.nonneg ok_w.Z h17),
    (Box.mem.lt (Box.mem.mul ok_j.t (Box.mem.sub ok_C (b_ground_mem ok_e ok_k ok_u))) (b_fence_mem ok_e ok_i ok_j ok_u ok_w) h18),
    (Box.mem.le (b_debt_mem ok_e ok_i ok_u) (Box.mem.mul (b_fence_mem ok_e ok_i ok_j ok_u ok_w) ok_w.P) h19),
    (Box.mem.le (Box.mem.mul (b_fence_mem ok_e ok_i ok_j ok_u ok_w) ok_w.Y) (b_slope_mem ok_e ok_i ok_j ok_k ok_u ok_w) h20),
    (Box.mem.le (Box.mem.mul (b_fence_mem ok_e ok_i ok_j ok_u ok_w) ok_w.Z) ok_u.R h21)⟩

end Mirror
end Boost.Chord
