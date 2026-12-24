/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.ShiftDefs

noncomputable section
open scoped Classical
namespace Boost.Offset

variable {A : Type} [Fintype A] {s : ℕ} (F : (Fin s → A) → ℕ)

theorem mass_le (v : Fin s → A) (k : ℕ) : mass F v k ≤ ∑ x, F x := by
  apply Finset.sum_le_sum
  intro x _
  split <;> simp

theorem mass_zero (v : Fin s → A) : mass F v 0 = ∑ x, F x := by simp [mass]

theorem mass_full (v : Fin s → A) : mass F v s = F v := by
  simp [mass, ← funext_iff]

namespace Shift

theorem mass_sum (v : Fin s → A) (j : Fin s) :
    (∑ q, mass F (put v j q) (j.val + 1)) = mass F v j.val := by
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have he (q : Fin (Fintype.card A)) :
      (∀ t, t.val < j.val + 1 → x t = put v j q t) ↔
        (∀ t, t.val < j.val → x t = v t) ∧ (Fintype.equivFin A) (x j) = q := by
    constructor
    · intro h
      refine ⟨fun t ht => ?_, ?_⟩
      · have hne : t ≠ j := fun h' => ht.ne (congrArg Fin.val h')
        simpa [put, hne] using h t (by omega)
      · exact (Fintype.equivFin A).eq_symm_apply.mp (by simpa [put] using h j (by omega))
    · rintro ⟨h,rfl⟩ t ht
      by_cases he : t = j
      · simp [put, he]
      · have hn : t.val ≠ j.val := mt Fin.ext he
        simpa [put, he] using h t (by omega)
  simp_rw [he]
  by_cases h : ∀ t, t.val < j.val → x t = v t
  · rw [if_pos h]
    simp only [and_iff_right h]
    simp
  · simp only [h, false_and, if_false, Finset.sum_const_zero]

variable [Nonempty A]

theorem exists_good (maximize : Bool) (v : Fin s → A) (j : Fin s) : ∃ q, good maximize F v j q := by
  have : Nonempty (Fin (Fintype.card A)) := ⟨⟨0, Fintype.card_pos⟩⟩
  by_contra! hn
  cases maximize
  · simp only [good, Bool.false_eq_true, if_false, not_le] at hn
    have h := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun q _ => hn q)
    rw [← Finset.mul_sum, mass_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h
    exact h.false
  · simp only [good, if_true, not_le] at hn
    have h := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun q _ => hn q)
    rw [← Finset.mul_sum, mass_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h
    exact h.false

theorem walk_step (maximize : Bool) (j : Fin s) :
    walk maximize F (j.val + 1) = step maximize F (walk maximize F j.val) j := by
  rw [walk, dif_pos j.isLt]

theorem walk_spec (maximize : Bool) (k : ℕ) (hk : k ≤ s) :
    if maximize then (∑ x, F x) ≤ Fintype.card A ^ k * mass F (walk maximize F k) k
    else Fintype.card A ^ k * mass F (walk maximize F k) k ≤ ∑ x, F x := by
  induction k with
  | zero => simp [mass_zero]
  | succ k ih =>
    let j : Fin s := ⟨k,hk⟩
    have h := Search.select_spec Fintype.card_pos (exists_good F maximize (walk maximize F k) j)
    have hw : walk maximize F (k+1) = step maximize F (walk maximize F k) j := walk_step F maximize j
    rw [hw, pow_succ, mul_assoc]
    specialize ih (Nat.le_of_succ_le hk)
    cases maximize <;> simp only [good, Bool.false_eq_true, if_false, if_true] at h ih ⊢
    · exact (Nat.mul_le_mul_left _ h).trans ih
    · exact ih.trans (Nat.mul_le_mul_left _ h)

end Shift

theorem pick_max [Nonempty A] : (∑ x, F x) ≤ Fintype.card A ^ s * F (pick true F) := by
  simpa only [pick, mass_full, if_true] using Shift.walk_spec F true s le_rfl

theorem pick_min [Nonempty A] : Fintype.card A ^ s * F (pick false F) ≤ ∑ x, F x := by
  simpa only [pick, mass_full, Bool.false_eq_true, if_false] using Shift.walk_spec F false s le_rfl

end Boost.Offset
