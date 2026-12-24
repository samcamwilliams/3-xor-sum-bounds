/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Boost.Offset
open Finset

private def tiltMass (A B n k : ℕ) := A ^ k * B ^ (n - k) * n.choose k

private theorem tiltMass_step (A B n k : ℕ) (hk : k < n) :
    ((k + 1) * B) * tiltMass A B n (k + 1) = ((n - k) * A) * tiltMass A B n k := by
  unfold tiltMass
  rw [pow_succ, show n - k = n - (k + 1) + 1 by omega, pow_succ B]
  calc
    _ = (n.choose (k + 1) * (k + 1)) * (A ^ k * A * B ^ (n - (k + 1)) * B) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq, show n - k = n - (k + 1) + 1 by omega]; ring

private theorem tiltMass_mode {L A B : ℕ} (hL : L = A + B) (hb : 0 < B)
    (q k : ℕ) (hk : k ≤ L * q) : tiltMass A B (L * q) k ≤ tiltMass A B (L * q) (A * q) := by
  have he : L * q = A * q + B * q := by rw [hL, add_mul]
  rcases le_total k (A * q) with hlo | hhi
  · induction hlo using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k h ih =>
      apply le_trans _ (ih (by omega))
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (k + 1) * B by positivity)
      rw [tiltMass_step _ _ _ _ (by omega)]
      apply Nat.mul_le_mul_right
      calc
        _ ≤ A * q * B := Nat.mul_le_mul_right _ h
        _ = B * q * A := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · induction k, hhi using Nat.le_induction with
    | base => exact le_rfl
    | succ k h ih =>
      apply le_trans _ (ih (by omega))
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (k + 1) * B by positivity)
      rw [tiltMass_step _ _ _ _ (by omega)]
      apply Nat.mul_le_mul_right
      calc
        _ ≤ B * q * A := Nat.mul_le_mul_right _ (by omega)
        _ = A * q * B := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem mask_tilt_choose_lb {L A B : ℕ} (hL : L = A + B) (hb : 0 < B) (q : ℕ) :
    L ^ (L * q) ≤ (L * q + 1) * (A ^ (A * q) * B ^ (B * q) * (L * q).choose (A * q)) := by
  have he : L * q = A * q + B * q := by rw [hL, add_mul]
  calc
    _ = ∑ k ∈ range (L * q + 1), tiltMass A B (L * q) k := by
      simpa only [hL, tiltMass, Nat.cast_id] using add_pow A B (L * q)
    _ ≤ ∑ _k ∈ range (L * q + 1), tiltMass A B (L * q) (A * q) := by
      exact sum_le_sum fun k hk => tiltMass_mode hL hb q k (Nat.lt_succ_iff.mp (mem_range.mp hk))
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_id, tiltMass,
        show L * q - A * q = B * q by omega]

theorem mask_tilt_sum_all {n : ℕ} (i : Finset (Fin n)) (t : ℝ) :
    (∑ j : Finset (Fin n), (2 : ℝ) ^ (n - (i \ j).card) * t ^ j.card) =
      (1 + 2 * t) ^ i.card * (2 + 2 * t) ^ (n - i.card) := by
  let weight := i.piecewise (fun _ => (1 : ℝ)) (fun _ => 2)
  calc
    _ = ∑ j : Finset (Fin n), (∏ _x ∈ j, (2 * t)) * ∏ x ∈ jᶜ, weight x := by
      refine sum_congr rfl fun j _ => ?_
      unfold weight
      rw [prod_piecewise, prod_const, prod_const, prod_const, one_pow, one_mul,
        mul_pow, mul_right_comm, ← pow_add]
      have hcard := card_sdiff_add_card_inter jᶜ i
      rw [show jᶜ ∩ i = i \ j by ext; simp [and_comm], card_compl, Fintype.card_fin] at hcard
      have hj := card_le_univ j
      rw [Fintype.card_fin] at hj
      congr 2
      omega
    _ = ∏ x, (2 * t + weight x) := (Fintype.prod_add (fun _ => 2 * t) weight).symm
    _ = ∏ x, i.piecewise (fun _ => (1 + 2 * t)) (fun _ => 2 + 2 * t) x := by
      refine prod_congr rfl fun x _ => ?_
      by_cases h : x ∈ i <;> simp [weight, piecewise, h, add_comm]
    _ = _ := by
      rw [prod_piecewise, univ_inter, prod_const, prod_const, ← compl_eq_univ_sdiff,
        card_compl, Fintype.card_fin]

theorem mask_tilt_sum {n a : ℕ} {t : ℝ} (ht : 0 < t) (S : Finset (Finset (Fin n)))
    (sz : ∀ j ∈ S, j.card = a) (i : Finset (Fin n)) (hi : i.card = a) :
    (∑ j ∈ S, (2 : ℝ) ^ (n - (i \ j).card)) * t ^ a ≤
      (1 + 2 * t) ^ a * (2 + 2 * t) ^ (n - a) := by
  calc
    _ = ∑ j ∈ S, (2 : ℝ) ^ (n - (i \ j).card) * t ^ j.card := by
      rw [sum_mul]
      exact sum_congr rfl fun j hj => by rw [sz j hj]
    _ ≤ ∑ j : Finset (Fin n), (2 : ℝ) ^ (n - (i \ j).card) * t ^ j.card := by
      exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun j _ _ => by positivity
    _ = _ := by rw [mask_tilt_sum_all, hi]

theorem mask_tilt_overhead {L q : ℕ} (hL : 10 ≤ L) (hq : L ≤ q) :
    2 * (L * q + 1) ≤ 2 ^ q := by
  have hq' := hL.trans hq
  have hh : 2 * (q * q + 1) ≤ 2 ^ q := by
    clear hq
    induction q, hq' using Nat.le_induction with
    | base => decide
    | succ q h ih =>
      have hm := Nat.mul_le_mul_right q h
      rw [pow_succ, Nat.succ_mul q (q+1), Nat.mul_succ q q]
      omega
  exact le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right q hq) _)) hh

private theorem mask_tilt_power {L A B D : ℕ} {t : ℝ}
    (hL : L = A + B) (ha : 0 < A) (ht : 0 < t)
    (hconst : (((1 + 2*t)*A)/(t*L))^A * (((2 + 2*t)*B)/L)^B ≤ (2 : ℝ)^D) (q : ℕ) :
    ((1 + 2*t)^(A*q) * (2 + 2*t)^(B*q)) * ((A : ℝ)^(A*q) * (B : ℝ)^(B*q)) ≤
      (L : ℝ)^(L*q) * (2^(D*q) * t^(A*q)) := by
  have hpos : 0 < L := by omega
  rw [div_pow, div_pow, div_mul_div_comm, div_le_iff₀ (by positivity),
    mul_pow t, mul_assoc (t^A), ← pow_add, ← hL] at hconst
  have hp := pow_le_pow_left₀ (by positivity) hconst q
  simp only [mul_pow, ← pow_mul] at hp
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans hp (le_of_eq (by ac_rfl)))

private theorem mask_tilt_size {L A B q size : ℕ} (hL : L = A + B) (hb : 0 < B)
    (hover : 2 * (L*q + 1) ≤ 2^q) (half : (L*q).choose (A*q) ≤ 2 * size) :
    (L : ℝ)^(L*q) ≤ (size : ℝ) * 2^q * ((A : ℝ)^(A*q) * (B : ℝ)^(B*q)) := by
  suffices L^(L*q) ≤ size * 2^q * (A^(A*q) * B^(B*q)) by exact_mod_cast this
  calc
    _ ≤ (L*q + 1) * (A^(A*q) * B^(B*q) * (2 * size)) :=
      (mask_tilt_choose_lb hL hb q).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ half))
    _ = size * (2 * (L*q + 1)) * (A^(A*q) * B^(B*q)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hover)

theorem mask_row_bound_tilt_raw {L A B D q : ℕ} {t : ℝ}
    (hL : L = A + B) (ha : 0 < A) (hb : 0 < B) (ht : 0 < t)
    (hconst : (((1 + 2*t)*A)/(t*L))^A * (((2 + 2*t)*B)/L)^B ≤ (2 : ℝ)^D)
    (hover : 2 * (L*q + 1) ≤ 2^q)
    (S : Finset (Finset (Fin (L*q)))) (sz : ∀ j ∈ S, j.card = A*q)
    (half : (L*q).choose (A*q) ≤ 2 * S.card) (i : Finset (Fin (L*q))) (hi : i.card = A*q) :
    (∑ j ∈ S, 2^(L*q - (i \ j).card) : ℕ) ≤ S.card * 2^((D+1)*q) := by
  have he : L*q - A*q = B*q := by rw [hL, add_mul, Nat.add_sub_cancel_left]
  have hs := mask_tilt_sum ht S sz i hi
  rw [he] at hs
  let factor := (A : ℝ)^(A*q) * (B : ℝ)^(B*q)
  have hf : 0 < factor := by unfold factor; positivity
  suffices (∑ j ∈ S, (2 : ℝ)^(L*q - (i \ j).card)) ≤ (S.card : ℝ) * 2^((D+1)*q) by
    exact_mod_cast this
  apply (mul_le_mul_iff_left₀ (pow_pos ht (A*q))).mp
  apply (mul_le_mul_iff_left₀ hf).mp
  calc
    _ ≤ ((1 + 2*t)^(A*q) * (2 + 2*t)^(B*q)) * factor := mul_le_mul_of_nonneg_right hs hf.le
    _ ≤ (L : ℝ)^(L*q) * (2^(D*q) * t^(A*q)) := mask_tilt_power hL ha ht hconst q
    _ ≤ ((S.card : ℝ) * 2^q * factor) * (2^(D*q) * t^(A*q)) :=
      mul_le_mul_of_nonneg_right (mask_tilt_size hL hb hover half) (by positivity)
    _ = _ := by rw [add_mul, one_mul, pow_add]; ring

theorem mask_row_bound_tilt {L A B C D q : ℕ} {t : ℝ}
    (hL : L = A + B) (ha : 0 < A) (hb : 0 < B) (ht : 0 < t)
    (hconst : (((1 + 2*t)*A)/(t*L))^A * (((2 + 2*t)*B)/L)^B ≤ (2 : ℝ)^D)
    (hcap : L - C ≤ D+1) (hq : 1 ≤ q) (hover : 2 * (L*q + 1) ≤ 2^q)
    (S : Finset (Finset (Fin (L*q)))) (sz : ∀ j ∈ S, j.card = A*q)
    (half : (L*q).choose (A*q) ≤ 2 * S.card) (i : Finset (Fin (L*q))) (hi : i.card = A*q) :
    (∑ j ∈ S, 2^(L*q - min (i \ j).card (C*q)) : ℕ) ≤ S.card * 2^((D+2)*q) := by
  have hc : L*q - C*q ≤ (D+1)*q := by
    rw [← Nat.sub_mul]
    exact Nat.mul_le_mul_right _ hcap
  calc
    _ ≤ ∑ j ∈ S, (2^(L*q - (i \ j).card) + 2^((D+1)*q) : ℕ) := by
      refine sum_le_sum fun j _ => ?_
      rcases le_total (i \ j).card (C*q) with h | h
      · rw [min_eq_left h]; exact Nat.le_add_right _ _
      · rw [min_eq_right h]
        exact (Nat.pow_le_pow_right (by decide) hc).trans (Nat.le_add_left _ _)
    _ ≤ S.card * 2^((D+1)*q) + S.card * 2^((D+1)*q) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id]
      exact Nat.add_le_add_right (mask_row_bound_tilt_raw hL ha hb ht hconst hover S sz half i hi) _
    _ ≤ _ := by
      rw [← Nat.mul_add, ← Nat.mul_two, ← pow_succ]
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by decide)
      rw [show D + 2 = D + 1 + 1 by omega, Nat.succ_mul (D+1) q]
      exact Nat.add_le_add_left hq _

end Boost.Offset
