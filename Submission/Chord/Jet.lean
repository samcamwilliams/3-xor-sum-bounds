/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Tactic.Ring
import Submission.Chord.BoxSound

namespace Boost.Chord

namespace Box

variable {a b : Box} {x y z : ℝ}

theorem numeral (n : ℕ) : (point n).mem n := boxSound.1 n
theorem mem.add (p : a.mem x) (q : b.mem y) : (a+b).mem (x+y) := boxSound.2.1 p q
theorem mem.sub (p : a.mem x) (q : b.mem y) : (a-b).mem (x-y) := boxSound.2.2.1 p q
theorem mem.mul (p : a.mem x) (q : b.mem y) : (a*b).mem (x*y) := boxSound.2.2.2.1 p q
theorem mem.div (p : a.mem x) (q : b.mem y) : (a/b).mem (x/y) := boxSound.2.2.2.2.1 p q
theorem mem.minimum (p : a.mem x) (q : b.mem y) : (min a b).mem (min x y) :=
  boxSound.2.2.2.2.2.1 p q
theorem mem.maximum (p : a.mem x) (q : b.mem y) : (max a b).mem (max x y) :=
  boxSound.2.2.2.2.2.2.1 p q
theorem mem.between (p : a.mem x) (q : b.mem y) (u : x ≤ z) (v : z ≤ y) :
    (hull a b).mem z := boxSound.2.2.2.2.2.2.2.1 p q u v
theorem mem.positive (p : a.mem x) (q : a.pos) : 0 < x := boxSound.2.2.2.2.2.2.2.2.1 p q
theorem mem.nonneg (p : a.mem x) (q : a.nn) : 0 ≤ x := boxSound.2.2.2.2.2.2.2.2.2 p q
theorem mem.le (p : a.mem x) (q : b.mem y) (h : (b-a).nn) : x ≤ y :=
  sub_nonneg.mp ((q.sub p).nonneg h)
theorem mem.lt (p : a.mem x) (q : b.mem y) (h : (b-a).pos) : x < y :=
  sub_pos.mp ((q.sub p).positive h)
theorem mem.sq (p : a.mem x) : (a*a).mem (x^2) := by rw [pow_two]; exact p.mul p
theorem mem.cube (p : a.mem x) : (a*a*a).mem (x^3) := by rw [pow_succ]; exact p.sq.mul p

theorem zero_mem : (0:Box).mem 0 := by change (point 0).mem _; simpa using numeral 0
theorem one_mem : (1:Box).mem 1 := by change (point 1).mem _; simpa using numeral 1
theorem two_mem : (2:Box).mem 2 := by change (point 2).mem _; simpa using numeral 2
theorem three_mem : (3:Box).mem 3 := by change (point 3).mem _; simpa using numeral 3
theorem four_mem : (4:Box).mem 4 := by change (point 4).mem _; simpa using numeral 4
theorem six_mem : (6:Box).mem 6 := by change (point 6).mem _; simpa using numeral 6
theorem seven_mem : (7:Box).mem 7 := by change (point 7).mem _; simpa using numeral 7
theorem ten_mem : (10:Box).mem 10 := by change (point 10).mem _; simpa using numeral 10
theorem tt_mem : (22:Box).mem 22 := by change (point 22).mem _; simpa using numeral 22
end Box

structure Pad where
  h : Box
  k : Box

structure Jet where
  mid : Box
  dx : Box
  dy : Box
  val : Box

namespace Jet

def const (m : Box) : Jet := ⟨m,0,0,m⟩

def put (p : Pad) (a b : Jet) (m x y : Box) : Jet :=
  let v := m+p.h*x+p.k*y
  ⟨m,x,y,⟨v.l,v.r,a.val.ok && b.val.ok && v.ok⟩⟩

def add (p : Pad) (a b : Jet) : Jet := put p a b (a.mid+b.mid) (a.dx+b.dx) (a.dy+b.dy)
def sub (p : Pad) (a b : Jet) : Jet := put p a b (a.mid-b.mid) (a.dx-b.dx) (a.dy-b.dy)
def mul (p : Pad) (a b : Jet) : Jet := put p a b (a.mid*b.mid)
  (a.dx*b.mid+a.val*b.dx) (a.dy*b.mid+a.val*b.dy)
def div (p : Pad) (a b : Jet) : Jet :=
  let q := a.mid/b.mid
  put p a b q ((a.dx-q*b.dx)/b.val) ((a.dy-q*b.dy)/b.val)

structure mem (x y : ℝ) (a : Jet) (u : ℝ) : Prop where
  val : a.val.mem u
  grad : a.val.ok = true → ∃ c d f : ℝ,
    a.mid.mem c ∧ a.dx.mem d ∧ a.dy.mem f ∧ c+x*d+y*f = u

end Jet

structure Tile (p : Pad) (x y : ℝ) : Prop where
  dx : p.h.mem x
  dy : p.k.mem y

open Box
namespace Tile

variable {p : Pad} {x y : ℝ} (t : Tile p x y)
variable {a b : Jet} {u v : ℝ}
include t

theorem const {m : Box} (h : m.mem u) : Jet.mem x y (.const m) u :=
  ⟨h,fun _ => ⟨u,0,0,h,zero_mem,zero_mem,by ring⟩⟩

private theorem lift {w : ℝ} {m dx dy : Box}
    (h : Jet.mem x y a u) (g : Jet.mem x y b v)
    (op : ∀ c d f l i j : ℝ, a.mid.mem c → a.dx.mem d → a.dy.mem f → c+x*d+y*f = u →
      b.mid.mem l → b.dx.mem i → b.dy.mem j → l+x*i+y*j = v →
      b.val.ok = true → m.ok = true → dx.ok = true →
      ∃ r s z : ℝ, m.mem r ∧ dx.mem s ∧ dy.mem z ∧ r+x*s+y*z = w) :
    Jet.mem x y (Jet.put p a b m dx dy) w := by
  have step (hs : (Jet.put p a b m dx dy).val.ok = true) :
      ∃ r s z : ℝ, m.mem r ∧ dx.mem s ∧ dy.mem z ∧ r+x*s+y*z = w := by
    change ((a.val.ok && b.val.ok) && (m.ok && (p.h.ok && dx.ok) && (p.k.ok && dy.ok))) = true at hs
    simp only [Bool.and_eq_true_iff] at hs
    obtain ⟨c,d,f,mc,md,mf,mu⟩ := h.grad hs.1.1
    obtain ⟨l,i,j,ml,mi,mj,mv⟩ := g.grad hs.1.2
    exact op _ _ _ _ _ _ mc md mf mu ml mi mj mv hs.1.2 hs.2.1.1 hs.2.1.2.2
  refine ⟨?_,step⟩
  intro hs
  obtain ⟨r,s,z,mr,ms,mz,hw⟩ := step hs
  rw [← hw]
  exact ((mr.add (t.dx.mul ms)).add (t.dy.mul mz)) (Bool.and_eq_true_iff.mp hs).2

theorem add (h : Jet.mem x y a u) (g : Jet.mem x y b v) : Jet.mem x y (.add p a b) (u+v) := by
  refine t.lift h g ?_
  intro c d f l i j mc md mf mu ml mi mj mv _ _ _
  exact ⟨_,_,_,mc.add ml,md.add mi,mf.add mj,by rw [← mu,← mv]; ring⟩

theorem sub (h : Jet.mem x y a u) (g : Jet.mem x y b v) : Jet.mem x y (.sub p a b) (u-v) := by
  refine t.lift h g ?_
  intro c d f l i j mc md mf mu ml mi mj mv _ _ _
  exact ⟨_,_,_,mc.sub ml,md.sub mi,mf.sub mj,by rw [← mu,← mv]; ring⟩

theorem mul (h : Jet.mem x y a u) (g : Jet.mem x y b v) : Jet.mem x y (.mul p a b) (u*v) := by
  refine t.lift h g ?_
  intro c d f l i j mc md mf mu ml mi mj mv _ _ _
  exact ⟨_,_,_,mc.mul ml,(md.mul ml).add (h.val.mul mi),(mf.mul ml).add (h.val.mul mj),
    by rw [← mu,← mv]; ring⟩

private theorem div_pos {m n : Box} (h : n.mem u) (e : (m/n).ok = true) : 0 < u := by
  change (m.ok && n.ok && decide (0 < n.l)) = true at e
  simp only [Bool.and_eq_true_iff] at e
  exact h.positive (Bool.and_eq_true_iff.mpr ⟨e.1.2,e.2⟩)

theorem div (h : Jet.mem x y a u) (g : Jet.mem x y b v) : Jet.mem x y (.div p a b) (u/v) := by
  refine t.lift h g ?_
  intro c d f l i j mc md mf mu ml mi mj mv _ ok ok'
  have q := mc.div ml
  refine ⟨_,_,_,q,(md.sub (q.mul mi)).div g.val,(mf.sub (q.mul mj)).div g.val,?_⟩
  have hl := t.div_pos ml ok
  have hv := t.div_pos g.val ok'
  field_simp
  rw [← mu,← mv]
  ring

theorem sq (h : Jet.mem x y a u) : Jet.mem x y (.mul p a a) (u^2) := by
  rw [pow_two]; exact t.mul h h

end Tile
end Boost.Chord
