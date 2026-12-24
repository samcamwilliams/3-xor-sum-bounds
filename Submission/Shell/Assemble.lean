/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Turn.Assemble

noncomputable section
open scoped Classical
open Fintype (card)
open Finset
namespace Boost.Shell
open Mid (Bits)
open Turn (Body)
open Wheel.Sites

set_option maxHeartbeats 1600000

theorem assemble {f b h t a free cost : ℕ} (S : Site) (E : Septs h ≃+ Septs t × Septs a)
    (Z : Turn.RBits f (Nat.pair t b) ≃ Septs t × S.Z) (Y : Bits f ≃ S.Y)
    (D : (Septs t → S.F) → Septs h → S.H → ℕ)
    (hz : ∀ F, D F 0 0 ≤ 2^free)
    (hd : ∀ F d, (∑ x, (D F d x : ℚ)) / (card S.H : ℚ) ≤ 2^free)
    (ht : (7:ℚ)^t * 2^(f+b) + 7^a * (7^t * (S.diag + 7^t * S.mix)) ≤ 7^t * 2^(f+b+3))
    (hfree : free ≤ f) (Penalty : S.H → ℕ)
    (hpen : (7:ℚ)^h * ((∑ x, (Penalty x : ℚ)) / (card S.H : ℚ)) ≤ 2^cost) :
    ∃ (F : Septs t → S.F) (L : Septs h →+ S.H),
      (∑ d, (S.buildRotor E F Z Y L).area d) ≤ 7^t * 2^(f+b+5) ∧
      (∑ d, D F d (L d)) ≤ 7^h * 2^(free+5) ∧
      (∑ d : Septs h with d ≠ 0, Penalty (L d)) ≤ 2^(cost+6) := by
  obtain ⟨F,hF⟩ := S.frames_bound (t := t)
  let A (d : Septs h) (x : S.H) := if d = 0 then (7:ℚ)^t * 2^(f+b) else S.expense E F d x
  let u := (7:ℚ)^t * 2^(f-free+b) / 7^h
  let v := (7:ℚ)^t * 2^(f+b) / 2^cost
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have cancel : (7:ℚ)^h * (u * 2^free) = 7^t * 2^(f+b) := by
    unfold u
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity), mul_assoc, ← pow_add,
      show f-free+b+free = f+b by omega]
  have cancelV : v * 2^cost = 7^t * 2^(f+b) := div_mul_cancel₀ _ (by positivity)
  obtain ⟨L,hL⟩ := random_linear S.seven (fun d x => A d x + u * D F d x +
    v * (if d = 0 then 0 else (Penalty x : ℚ)))
  let P := S.buildRotor E F Z Y L
  have area (d : Septs h) : (P.area d : ℚ) ≤ A d (L d) := by
    unfold A
    split_ifs
    · have harea : P.area d ≤ card (Body f (Nat.pair t b)) := card_image_le.trans (by rw [card_univ])
      apply (Nat.cast_le.mpr harea).trans
      rw [Site.body_pair_card]
      simp
    · exact S.rotor_area E F Z Y L d
  have bound : ((∑ d, P.area d : ℕ) : ℚ) + u * ((∑ d, D F d (L d) : ℕ) : ℚ) +
      v * ((∑ d : Septs h with d ≠ 0, Penalty (L d) : ℕ) : ℚ) ≤ 7^t * 2^(f+b+5) := by
    rw [Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, sum_filter]
    simp only [ne_eq, ite_not, mul_sum, ← sum_add_distrib]
    refine (sum_le_sum fun d _ => add_le_add (add_le_add (area d) le_rfl) le_rfl).trans (hL.trans ?_)
    calc
      _ ≤ ∑ d : Septs h, (((if d = 0 then (7:ℚ)^t * 2^(f+b) else 0) +
          (∑ x, S.expense E F d x) / (card S.H : ℚ)) + u * 2^free +
          v * ((∑ x, (Penalty x : ℚ)) / (card S.H : ℚ))) := by
        refine sum_le_sum fun d _ => ?_
        by_cases hd' : d = 0
        · subst d
          simp only [A, if_true]
          rw [mul_zero]
          exact add_le_add (add_le_add (le_add_of_nonneg_right (div_nonneg (sum_nonneg fun x _ =>
            sum_nonneg fun i _ => S.cost_nn _ _ _) (Nat.cast_nonneg _)))
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hz F) hu.le)) (by positivity)
        · simp only [A,hd',if_false,zero_add,sum_add_distrib,← mul_sum,add_div,mul_div_assoc]
          exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hd F d) hu.le)) le_rfl
      _ ≤ _ := by
        rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,Site.sum_expense]
        simp only [sum_const,card_univ,septs_card,sum_ite_eq',mem_univ,if_true,nsmul_eq_mul,
          Nat.cast_pow,Nat.cast_ofNat]
        rw [cancel, mul_left_comm ((7:ℚ)^h) v]
        refine (add_le_add (add_le_add (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hF (by positivity))) le_rfl)
          (mul_le_mul_of_nonneg_left hpen hv.le)).trans ?_
        refine (add_le_add (add_le_add ht le_rfl) le_rfl).trans ?_
        rw [cancelV, pow_add _ _ 3, pow_add _ _ 5]
        linarith only [show 0 < (7:ℚ)^t * 2^(f+b) by positivity]
  have pair := (le_add_of_nonneg_right (mul_nonneg hv.le (Nat.cast_nonneg _))).trans bound
  refine ⟨F,L,?_,?_,?_⟩
  · have h₁ := (le_add_of_nonneg_right (mul_nonneg hu.le (Nat.cast_nonneg _))).trans pair
    exact_mod_cast h₁
  · have h₂ := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans pair
    have eq : (7:ℚ)^t * 2^(f+b+5) = u * (7^h * 2^(free+5)) := by
      rw [pow_add _ (f+b) 5, pow_add _ free 5, ← mul_assoc, ← cancel]
      ring
    rw [eq] at h₂
    exact_mod_cast (le_of_mul_le_mul_left h₂ hu)
  · have h₃ := (le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg hu.le (Nat.cast_nonneg _)))).trans bound
    have eq : (7:ℚ)^t * 2^(f+b+5) = v * 2^(cost+5) := by
      rw [pow_add _ (f+b) 5, pow_add _ cost 5, ← mul_assoc, ← mul_assoc, cancelV]
    rw [eq] at h₃
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) (show cost+5 ≤ cost+6 by omega))
    exact_mod_cast (le_of_mul_le_mul_left h₃ hv)

end Boost.Shell
