/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Jet

namespace Boost.Chord

structure Quad where
  mid : Box
  dx : Jet
  dy : Jet
  val : Jet

namespace Quad

def const (b : Box) : Quad := ⟨b, .const 0, .const 0, .const b⟩

def add (p : Pad) (a b : Quad) : Quad :=
  ⟨a.mid + b.mid, .add p a.dx b.dx, .add p a.dy b.dy, .add p a.val b.val⟩

def sub (p : Pad) (a b : Quad) : Quad :=
  ⟨a.mid - b.mid, .sub p a.dx b.dx, .sub p a.dy b.dy, .sub p a.val b.val⟩

def mul (p : Pad) (a b : Quad) : Quad :=
  let slope := fun d e => Jet.add p (.mul p d (.const b.mid)) (.mul p a.val e)
  ⟨a.mid * b.mid, slope a.dx b.dx, slope a.dy b.dy, .mul p a.val b.val⟩

def div (p : Pad) (a b : Quad) : Quad :=
  let q := a.mid / b.mid
  let slope := fun d e => Jet.div p (.sub p d (.mul p (.const q) e)) b.val
  ⟨q, slope a.dx b.dx, slope a.dy b.dy, .div p a.val b.val⟩

structure mem (x y : ℝ) (a : Quad) (u : ℝ) : Prop where
  val : Jet.mem x y a.val u
  grad : a.val.val.ok = true → a.mid.ok = true → ∃ c d f : ℝ,
    a.mid.mem c ∧ Jet.mem x y a.dx d ∧ Jet.mem x y a.dy f ∧ c+x*d+y*f = u

end Quad

variable {p : Pad} {x y u v : ℝ} {a b : Quad}

theorem Tile.quad (t : Tile p x y) {m : Box} (h : m.mem u) : Quad.mem x y (.const m) u :=
  ⟨t.const h, fun _ _ => ⟨u, 0, 0, h, t.const Box.zero_mem, t.const Box.zero_mem, by ring⟩⟩

namespace Quad

private theorem put_ok {s t : Jet} {m d f : Box}
    (h : (Jet.put p s t m d f).val.ok = true) :
    (s.val.ok = true ∧ t.val.ok = true) ∧ d.ok = true := by
  change ((s.val.ok && t.val.ok) && (m.ok && (p.h.ok && d.ok) && (p.k.ok && f.ok))) = true at h
  simp only [Bool.and_eq_true_iff] at h
  exact ⟨h.1, h.2.1.2.2⟩

theorem mem.add (ha : mem x y a u) (hb : mem x y b v) (t : Tile p x y) :
    mem x y (.add p a b) (u+v) := by
  refine ⟨t.add ha.val hb.val, fun hv hm => ?_⟩
  have ok := (put_ok hv).1
  change (a.mid.ok && b.mid.ok) = true at hm
  obtain ⟨ma, mb⟩ := Bool.and_eq_true_iff.mp hm
  obtain ⟨c,d,f,mc,md,mf,mu⟩ := ha.grad ok.1 ma
  obtain ⟨l,i,j,ml,mi,mj,mv⟩ := hb.grad ok.2 mb
  exact ⟨_,_,_,mc.add ml,t.add md mi,t.add mf mj,by rw [← mu,← mv]; ring⟩

theorem mem.sub (ha : mem x y a u) (hb : mem x y b v) (t : Tile p x y) :
    mem x y (.sub p a b) (u-v) := by
  refine ⟨t.sub ha.val hb.val, fun hv hm => ?_⟩
  have ok := (put_ok hv).1
  change (a.mid.ok && b.mid.ok) = true at hm
  obtain ⟨ma, mb⟩ := Bool.and_eq_true_iff.mp hm
  obtain ⟨c,d,f,mc,md,mf,mu⟩ := ha.grad ok.1 ma
  obtain ⟨l,i,j,ml,mi,mj,mv⟩ := hb.grad ok.2 mb
  exact ⟨_,_,_,mc.sub ml,t.sub md mi,t.sub mf mj,by rw [← mu,← mv]; ring⟩

theorem mem.mul (ha : mem x y a u) (hb : mem x y b v) (t : Tile p x y) :
    mem x y (.mul p a b) (u*v) := by
  refine ⟨t.mul ha.val hb.val, fun hv hm => ?_⟩
  have ok := (put_ok hv).1
  change (a.mid.ok && b.mid.ok) = true at hm
  obtain ⟨ma, mb⟩ := Bool.and_eq_true_iff.mp hm
  obtain ⟨c,d,f,mc,md,mf,mu⟩ := ha.grad ok.1 ma
  obtain ⟨l,i,j,ml,mi,mj,mv⟩ := hb.grad ok.2 mb
  exact ⟨_,_,_,mc.mul ml,t.add (t.mul md (t.const ml)) (t.mul ha.val mi),
    t.add (t.mul mf (t.const ml)) (t.mul ha.val mj),by rw [← mu,← mv]; ring⟩

private theorem div_ok {m n : Box} (h : (m/n).ok = true) :
    (m.ok = true ∧ n.ok = true) ∧ n.pos = true := by
  change (m.ok && n.ok && decide (0 < n.l)) = true at h
  simp only [Box.pos, Bool.and_eq_true_iff] at h ⊢
  exact ⟨h.1, h.1.2, h.2⟩

theorem mem.div (ha : mem x y a u) (hb : mem x y b v) (t : Tile p x y) :
    mem x y (.div p a b) (u/v) := by
  refine ⟨t.div ha.val hb.val, fun hv hm => ?_⟩
  have ok := put_ok hv
  have mok := div_ok (m := a.mid) (n := b.mid) hm
  obtain ⟨c,d,f,mc,md,mf,mu⟩ := ha.grad ok.1.1 mok.1.1
  obtain ⟨l,i,j,ml,mi,mj,mv⟩ := hb.grad ok.1.2 mok.1.2
  have hq := mc.div ml
  refine ⟨_,_,_,hq,t.div (t.sub md (t.mul (t.const hq) mi)) hb.val,
    t.div (t.sub mf (t.mul (t.const hq) mj)) hb.val,?_⟩
  have hl := ml.positive mok.2
  have hp := hb.val.val.positive (div_ok ok.2).2
  field_simp
  rw [← mu,← mv]
  ring

theorem mem.sq (ha : mem x y a u) (t : Tile p x y) : mem x y (.mul p a a) (u^2) := by
  rw [pow_two]; exact ha.mul ha t

private def mag (m : Box) : ℤ := max (-m.l) m.r

private def pd (A B C D E F : Box) : Bool :=
  let d := mag D
  let e := mag E
  let f := mag F
  let minor := 4*B.l*C.l - f*f
  A.ok && (B.ok && C.ok && D.ok && E.ok && F.ok &&
    decide (0 < B.l) && decide (0 < minor) &&
    decide (0 < A.l*minor - B.l*e*e - C.l*d*d - d*e*f))

def test (a : Quad) : Bool :=
  a.val.val.ok && a.dx.val.ok && a.dy.val.ok &&
    pd a.mid a.dx.dx a.dy.dy a.dx.mid a.dy.mid (a.dx.dy+a.dy.dx)

private theorem form_pos (A B C d e f X Y : ℝ)
    (hb : 0 < B) (hm : 0 < 4*B*C-f*f)
    (hd : 0 < A*(4*B*C-f*f) - B*e*e - C*d*d - d*e*f) :
    0 < A + B*X^2 + C*Y^2 - d*X - e*Y - f*(X*Y) := by
  let M := 4*B*C-f*f
  have hm' : 0 < M := hm
  apply pos_of_mul_pos_right _ (show 0 ≤ 4*B*M by positivity)
  calc
    0 < M*(2*B*X-f*Y-d)^2 + (M*Y-2*B*e-f*d)^2 +
        4*B*(A*M-B*e*e-C*d*d-d*e*f) :=
      add_pos_of_nonneg_of_pos (by positivity) (mul_pos (by positivity) hd)
    _ = _ := by unfold M; ring

private theorem cross_bound {m : Box} {z : ℝ} (h : m.mem z) (ok : m.ok = true) (w : ℝ) :
    -(mag m : ℝ) * |w| ≤ z * scale * w := by
  have bound : |z * scale| ≤ (mag m : ℝ) := by
    rw [mag, Int.cast_max, Int.cast_neg, abs_le]
    exact ⟨neg_le.mp ((neg_le_neg (h ok).1).trans (le_max_left _ _)),
      (h ok).2.trans (le_max_right _ _)⟩
  rw [neg_mul]
  refine le_trans ?_ (neg_abs_le (z * scale * w))
  rw [abs_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right bound (abs_nonneg w))

private theorem pd_pos {A B C D E F : Box} {a b c d e f : ℝ}
    (ha : A.mem a) (hb : B.mem b) (hc : C.mem c) (hd : D.mem d) (he : E.mem e)
    (hf : F.mem f) (ok : pd A B C D E F) :
    0 < a + b*x^2 + c*y^2 + d*x + e*y + f*(x*y) := by
  simp only [pd, Bool.and_eq_true_iff, decide_eq_true_eq] at ok
  obtain ⟨oa,⟨⟨⟨⟨⟨⟨ob,oc⟩,od⟩,oe⟩,of'⟩,bp⟩,mp⟩,dp⟩ := ok
  have pos := form_pos A.l B.l C.l (mag D) (mag E) (mag F) |x| |y|
    (by exact_mod_cast bp) (by exact_mod_cast mp) (by exact_mod_cast dp)
  rw [sq_abs, sq_abs, ← abs_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
    ← neg_mul, ← neg_mul, ← neg_mul] at pos
  have bound := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (ha oa).1
    (mul_le_mul_of_nonneg_right (hb ob).1 (sq_nonneg x)))
    (mul_le_mul_of_nonneg_right (hc oc).1 (sq_nonneg y)))
    (cross_bound hd od x)) (cross_bound he oe y)) (cross_bound hf of' (x*y))
  apply pos_of_mul_pos_left _ (show 0 ≤ (scale : ℝ) from Int.cast_nonneg (by decide))
  exact (pos.trans_le bound).trans_eq (by ring)

theorem mem.positive {x y : ℝ} {a : Quad} {u : ℝ} (ha : mem x y a u) (ok : a.test) : 0 < u := by
  simp only [test, Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨hv,hx⟩,hy⟩,hp⟩ := ok
  have hm : a.mid.ok = true := (Bool.and_eq_true_iff.mp hp).1
  obtain ⟨c,d,e,mc,md,me,hu⟩ := ha.grad hv hm
  obtain ⟨l,i,j,ml,mi,mj,hd⟩ := md.grad hx
  obtain ⟨r,s,t,mr,ms,mt,he⟩ := me.grad hy
  have pos := pd_pos (x := x) (y := y) mc mi mt ml mr (mj.add ms) hp
  rw [← hu, ← hd, ← he]
  exact pos.trans_eq (by ring)

end Quad
end Boost.Chord
