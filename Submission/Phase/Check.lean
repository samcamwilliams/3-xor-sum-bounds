/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Phase.Power
import Submission.Phase.Budget

namespace Boost.Phase

structure Table where
  num : Cost
  den : Cost
  bits : Cost
  cnt : Cost

def Table.code (t : Table) : Code :=
  ⟨fun k i => (t.num k i : ℚ) / t.den k i, t.bits, t.cnt⟩

def Table.good (t : Table) (L R k i : ℕ) : Bool :=
  let x := t.num k i
  let y := t.den k i
  decide (0 < x ∧ 0 < y ∧ t.bits k i ≤ R ∧ t.cnt k i ≤ R) &&
    power y x L (t.bits k i) && Up.check x y L (t.bits k i) 1 &&
    Up.check (k.choose i * x) y L (t.cnt k i) 1

theorem Table.correct (t : Table) (L R k : ℕ)
    (ok : ∀ j : Fin (k+1), t.good L R k j = true)
    (hs : (∑ j ∈ Finset.range (k+1), units t.code.law k j) = 1) : Encodes t.code L R k := by
  have get (j : ℕ) (hj : j ≤ k) := ok ⟨j,Nat.lt_succ_of_le hj⟩
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at get
  refine ⟨⟨fun i _ => by change (0:ℚ) ≤ (t.num k i : ℚ) / t.den k i; positivity,hs⟩,?_,?_,?_,
    fun j hj => (get j hj).1.1.1.2.2.1, fun j hj => (get j hj).1.1.1.2.2.2⟩
  · intro j hj
    obtain ⟨⟨⟨⟨hx,hy,_⟩,hp⟩,_⟩,_⟩ := get j hj
    have lo := power_ok _ _ _ _ hp hx
    rw [← inv_div,inv_pow, inv_le_iff_one_le_mul₀ (by positivity)] at lo
    rw [mul_comm] at lo
    exact lo
  · intro j hj
    obtain ⟨⟨⟨⟨_,hy,_⟩,_⟩,hp⟩,_⟩ := get j hj
    have hi := Up.check_ok _ _ _ _ _ hp hy
    rw [pow_one] at hi
    exact hi
  · intro j hj
    obtain ⟨⟨⟨⟨_,hy,_⟩,_⟩,_⟩,hp⟩ := get j hj
    have hi := Up.check_ok _ _ _ _ _ hp hy
    rw [pow_one,Nat.cast_mul,mul_div_assoc] at hi
    exact hi

end Boost.Phase
