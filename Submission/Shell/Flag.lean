/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Wheel.Random

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell

variable {k h : ℕ}

private def prefixSepts (hk : k ≤ h) : Septs h →+ Septs k where
  toFun x i := x (Fin.castLE hk i)
  map_zero' := rfl
  map_add' _ _ := rfl

private def padSepts (h : ℕ) (x : Septs k) : Septs h :=
  fun i => if hi : i.val < k then x ⟨i.val, hi⟩ else 0

private theorem prefix_pad (hk : k ≤ h) (x : Septs k) :
    prefixSepts hk (padSepts h x) = x := by
  funext i
  change padSepts h x (Fin.castLE hk i) = x i
  simp [padSepts, i.isLt]

private theorem prefix_avg (hk : k ≤ h) (a : ℕ) :
    (∑ y : Septs h, if prefixSepts hk y = 0 then 7^k * a else 0) = card (Septs h) * a := by
  have shift (z : Septs k) :
      (∑ y : Septs h, if prefixSepts hk y = 0 then a else 0) =
      ∑ y : Septs h, if prefixSepts hk y = z then a else 0 := by
    apply Fintype.sum_equiv (Equiv.addRight (padSepts h z))
    intro y
    simp [map_add, prefix_pad]
  calc
    _ = ∑ _z : Septs k, ∑ y : Septs h, if prefixSepts hk y = 0 then a else 0 := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Septs k)))]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : prefixSepts hk y = 0 <;> simp [hy]
    _ = ∑ z : Septs k, ∑ y : Septs h, if prefixSepts hk y = z then a else 0 :=
      Finset.sum_congr rfl fun z _ => shift z
    _ = _ := by rw [Finset.sum_comm]; simp

private theorem good_linear {J : ℕ} (n : Fin (J+1) → ℕ) (hn : ∀ r, n r ≤ h)
    (A : Septs h → ℕ) (T : ℕ) (hA : (∑ x, A x) ≤ T) :
    ∃ L : Septs h →+ Septs h, ∀ r,
      (∑ x, if x ≠ 0 ∧ prefixSepts (hn r) (L x) = 0 then 7^(n r) * A x else 0) ≤
        (J+1) * T := by
  let cost (x y : Septs h) := ∑ r, if x ≠ 0 ∧ prefixSepts (hn r) y = 0 then
    7^(n r) * A x else 0
  have seven (x : Septs h) : (7 : ℕ) • x = 0 := by
    funext i
    exact (show ∀ z : ZMod 7, (7 : ℕ) • z = 0 by decide) (x i)
  obtain ⟨L, hL⟩ := Wheel.Sites.random_linear seven (fun x y => (cost x y : ℚ))
  have bound (x : Septs h) :
      (if x = 0 then (cost x 0 : ℚ) else (∑ y, (cost x y : ℚ)) / (card (Septs h) : ℚ)) ≤
        (((J+1) * A x : ℕ) : ℚ) := by
    by_cases hx : x = 0
    · simp [hx, cost]; positivity
    rw [if_neg hx, div_le_iff₀ (by positivity)]
    norm_cast
    simp only [cost, hx, ne_eq, not_false_eq_true, true_and]
    rw [Finset.sum_comm]
    simp only [prefix_avg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact le_of_eq (by ring)
  have total : (∑ x, cost x (L x)) ≤ (J+1) * T := by
    have hsum := hL.trans (Finset.sum_le_sum (fun x _ => bound x))
    norm_cast at hsum
    rw [← Finset.mul_sum] at hsum
    exact hsum.trans (Nat.mul_le_mul_left _ hA)
  refine ⟨L, fun r => le_trans ?_ total⟩
  apply Finset.sum_le_sum
  intro x _
  exact Finset.single_le_sum (f := fun s => if x ≠ 0 ∧ prefixSepts (hn s) (L x) = 0 then
    7^(n s) * A x else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)

theorem random_flag (J v h : ℕ) (hsize : J * v = h) (hJ : 0 < J)
    (A : Septs h → ℕ) (T : ℕ) (hA : (∑ x, A x) ≤ T) :
    ∃ (C : Fin (J+1) → Finset (Septs h)) (slot : Fin (J+1) → Septs h → Septs h),
      C 0 = {0} ∧ Monotone C ∧ C (Fin.last J) = Finset.univ ∧
      (∀ r x y, slot r x = slot r y ↔ x - y ∈ C r) ∧
      (∀ r, (Finset.univ.image (slot r)).card ≤ 7^(v*(J-r.val))) ∧
      ∀ r, 7^(v*(J-r.val)) * ∑ x ∈ (C r).erase 0, A x ≤ (J+1)*T := by
  let n (r : Fin (J+1)) := v * (J - r.val)
  have hn (r : Fin (J+1)) : n r ≤ h := by
    rw [← hsize, mul_comm J]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  obtain ⟨L, hL⟩ := good_linear n hn A T hA
  let C (r : Fin (J+1)) : Finset (Septs h) :=
    if r = 0 then {0} else Finset.univ.filter fun x => prefixSepts (hn r) (L x) = 0
  let slot (r : Fin (J+1)) (x : Septs h) :=
    if r = 0 then x else padSepts h (prefixSepts (hn r) (L x))
  have mem (r : Fin (J+1)) (hr : r ≠ 0) (x : Septs h) :
      x ∈ C r ↔ prefixSepts (hn r) (L x) = 0 := by simp [C, hr]
  refine ⟨C, slot, by simp [C], ?_, ?_, ?_, ?_, ?_⟩
  · intro r s hrs x hx
    by_cases hs : s = 0
    · have hr : r = 0 := le_antisymm (hrs.trans_eq hs) (Fin.zero_le _)
      rwa [hs, ← hr]
    rw [mem s hs]
    by_cases hr : r = 0
    · have hx0 : x = 0 := by simpa [C, hr] using hx
      simp [hx0]
    rw [mem r hr] at hx
    have hns : n s ≤ n r := Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hrs _)
    funext i
    exact congrFun hx (Fin.castLE hns i)
  · have hlast : Fin.last J ≠ 0 := by
      intro he
      have := congrArg Fin.val he
      simp at this
      omega
    ext x
    simp only [mem _ hlast, Finset.mem_univ, iff_true]
    funext i
    have hi := i.isLt
    simp [n] at hi
  · intro r x y
    by_cases hr : r = 0
    · simp [slot, C, hr, sub_eq_zero]
    have inj : Function.Injective (padSepts h : Septs (n r) → Septs h) :=
      Function.LeftInverse.injective (prefix_pad (hn r))
    rw [mem r hr, map_sub, map_sub, sub_eq_zero]
    simp only [slot, if_neg hr, inj.eq_iff]
  · intro r
    by_cases hr : r = 0
    · rw [hr]
      apply Finset.card_image_le.trans
      rw [Finset.card_univ, septs_card, Fin.val_zero, Nat.sub_zero, mul_comm v J, hsize]
    have sub : Finset.univ.image (slot r) ⊆
        Finset.univ.image (padSepts h : Septs (n r) → Septs h) := by
      intro z hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨prefixSepts (hn r) (L x), Finset.mem_univ _,
        by simp [slot, hr]⟩
    apply (Finset.card_le_card sub).trans
    apply Finset.card_image_le.trans
    rw [Finset.card_univ, septs_card]
  · intro r
    by_cases hr : r = 0
    · simp [C, hr]
    have erase : (C r).erase 0 =
        Finset.univ.filter fun x => x ≠ 0 ∧ prefixSepts (hn r) (L x) = 0 := by
      ext x
      simp only [Finset.mem_erase, mem r hr, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [erase, Finset.mul_sum, Finset.sum_filter]
    exact hL r

end Boost.Shell
