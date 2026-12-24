/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.ShiftGreedyDefs
import Submission.Offset.ShiftDiff

noncomputable section
open scoped Classical
namespace Boost.Offset
variable {C : Type} [Fintype C] [AddCommGroup C] {m s : ℕ}
    (R : Fin m → Fin m → Duel C s)

namespace Greedy

theorem triangular (f : Fin m → Fin m → ℕ) :
    offSum f = ∑ i, ∑ j, if j < i then f i j + f j i else 0 := by
  have split (i j : Fin m) : (if j < i then f i j + f j i else 0) =
      (if j < i then f i j else 0) + (if j < i then f j i else 0) := by
    split <;> simp
  simp_rw [split, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then f j i else 0)]
  unfold offSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h.ne, h, h.not_gt]
  · simp [h]
  · simp [h.ne', h, h.not_gt]

omit [Fintype C] [AddCommGroup C] in
theorem cost_sum : (∑ i, cost R i) = m ^ 2 + duelWork R := by
  rw [duelWork, triangular]
  simp [cost, price, Finset.sum_add_distrib, pow_two, add_comm]

theorem mass_score (i : Fin m) (v : Fin m → Wrd C s) (w : Wrd C s) (k : ℕ) :
    mass (score R i v) w k = ∑ j, if j < i then
      mass (R i j).hist (w - v j) k + mass (R j i).hist (v j - w) k else 0 := by
  unfold mass score
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j < i
  · simp only [if_pos h, ite_add_zero, Finset.sum_add_distrib]
    congr 1
    · refine Fintype.sum_equiv (Equiv.subRight (v j)) _ _ fun z => ?_
      simp only [Equiv.subRight_apply, Pi.sub_apply, sub_left_inj]
    · refine Fintype.sum_equiv (Equiv.subLeft (v j)) _ _ fun z => ?_
      simp only [Equiv.subLeft_apply, Pi.sub_apply, sub_right_inj]
  · simp [h]

theorem total (i : Fin m) (v : Fin m → Wrd C s) :
    (∑ z, score R i v z) = ∑ j, if j < i then
      (∑ z, (R i j).hist z) + (∑ z, (R j i).hist z) else 0 := by
  simpa only [mass_zero] using mass_score R i v 0 0

theorem run_succ (i : Fin m) : run R (i.val+1) = update R i (run R i.val) := by
  rw [run, dif_pos i.isLt]

theorem stable (i : Fin m) {k l : ℕ} (hi : i.val < k) (hl : k ≤ l) : run R l i = run R k i := by
  induction l, hl using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [run]
    split
    · rename_i h
      have ne : i ≠ (⟨t,h⟩ : Fin m) := fun he => by
        have : i.val = t := congrArg Fin.val he
        omega
      rw [update, Function.update_of_ne ne, ih]
    · exact ih

theorem chosen (i : Fin m) : duelPick R i = pick false (score R i (run R i.val)) := by
  rw [duelPick, stable R i (Nat.lt_succ_self _) i.isLt, run_succ, update,
    Function.update_self]

theorem row_bound (i : Fin m) : Fintype.card C ^ s *
    (∑ j, if j < i then (R i j).hist (duelPick R i - duelPick R j) +
      (R j i).hist (duelPick R j - duelPick R i) else 0) ≤
    ∑ j, if j < i then (∑ z, (R i j).hist z) + (∑ z, (R j i).hist z) else 0 := by
  rw [← total R i (run R i.val)]
  refine le_trans (le_of_eq ?_) (pick_min (score R i (run R i.val)))
  rw [← chosen]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j < i
  · have he : duelPick R j = run R i.val j := stable R j h i.isLt.le
    rw [he]
  · simp [h]

end Greedy

theorem duelPick_spec : Fintype.card C ^ s * duelHits R (duelPick R) ≤ duelMass R := by
  rw [duelHits, duelMass, Greedy.triangular, Greedy.triangular, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Greedy.row_bound R i

end Boost.Offset
