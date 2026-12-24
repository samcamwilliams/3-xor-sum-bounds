/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.PlanDefs
import Submission.Offset.ShiftGreedyMath
import Mathlib.Algebra.Order.Chebyshev

noncomputable section
open scoped Classical
open Finset
namespace Boost.Offset.PlanBuild

variable {X Y : Type} [Fintype X] {m s : ℕ}

theorem support [DecidableEq Y] (f : X → Y) :
    Fintype.card X ^ 2 ≤ (univ.image f).card * col f := by
  let count (y : Y) := ∑ x, if f x = y then 1 else (0 : ℕ)
  have h (g : Y → ℕ) : ∑ y ∈ univ.image f, count y * g y = ∑ x, g (f x) := by
    simp only [count, sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_ite_eq, if_pos (mem_image_of_mem _ (mem_univ x))]
  have h1 : (∑ y ∈ univ.image f, count y) = Fintype.card X := by
    simpa using h (fun _ => 1)
  have h2 : (∑ y ∈ univ.image f, count y ^ 2) = col f := by
    simp only [sq]
    rw [h count]
    unfold col count
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      by_cases he : f x = f y <;> simp [he]
  have hs := sq_sum_le_card_mul_sum_sq (s := univ.image f) (f := count)
  rwa [h1, h2, Nat.cast_id] at hs

theorem col_words (f : Fin s → X → Y) :
    col (fun x : Wrd X s => fun t => f t (x t)) = ∏ t, col (f t) := by
  unfold col
  rw [Fintype.prod_sum (κ := fun _ => X) (fun t x => ∑ y, if f t x = f t y then 1 else 0)]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum (κ := fun _ => X) (fun t y => if f t (x t) = f t y then 1 else 0)]
  refine sum_congr rfl fun y _ => ?_
  split
  · next h =>
      symm
      exact prod_eq_one fun t _ => if_pos (congrFun h t)
  · next h =>
      obtain ⟨t, ht⟩ := Function.ne_iff.mp h
      symm
      exact prod_eq_zero (mem_univ t) (if_neg ht)

omit [Fintype X] in
theorem offSum_bound (f : Fin m → Fin m → ℕ) (b : ℕ) (h : ∀ i j, f i j ≤ b) :
    offSum f ≤ m ^ 2 * b := by
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, b := by
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => by split; exact Nat.zero_le _; exact h i j
    _ = _ := by simp [sq, mul_assoc]

def pairCol (f : Fin m → X → Y) (i j : Fin m) :=
  ∑ x, ∑ y, if f i x = f j y then 1 else (0 : ℕ)

theorem col_split (f : Fin m → X → Y) :
    col (fun z : Fin m × X => f z.1 z.2) = (∑ i, col (f i)) + offSum (pairCol f) := by
  unfold col offSum
  rw [Fintype.sum_prod_type, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [Fintype.sum_prod_type]
  rw [sum_comm]
  change ∑ j, pairCol f i j = pairCol f i i + ∑ j, if i = j then 0 else pairCol f i j
  have hd : pairCol f i i = ∑ j, if i = j then pairCol f i j else 0 := by simp
  rw [hd, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split <;> simp

variable {K H : Type} [AddCommGroup K] [AddCommGroup H] [Fintype K] [Fintype H]
  {L : ℕ} (w : Fin L → K × H) (M : Fin m → Wrd (Mask L) s)

theorem work_bound : duelWork (rows w M) ≤ m ^ 2 * (2 * Fintype.card (K × Cube L) ^ s) := by
  apply offSum_bound
  intro i j
  simp [Duel.work, rows, two_mul]

theorem row_total (i j : Fin m) : (∑ v, (rows w M i j).hist v) = col (chart w) ^ s := by
  unfold Duel.hist
  rw [diff_sum]
  have he : col (fun z : Wrd (K × Cube L) s => chart w ∘ z) = col (chart w) ^ s := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using! col_words (fun _ : Fin s => chart w)
  rw [← he, col]
  refine Fintype.sum_equiv (Radix.all s) _ _ fun x => ?_
  refine Fintype.sum_equiv (Radix.all s) _ _ fun y => ?_
  simp only [rows, key, Radix.code_injective.eq_iff]
  split <;> rfl

theorem duel_bound : duelMass (rows w M) ≤ m ^ 2 * col (chart w) ^ s :=
  offSum_bound _ _ (fun i j => (row_total w M i j).le)

omit [Fintype K] [Fintype H] in
theorem point_iff (P : Plan (K × H) L m s) (i j : Fin m) (x y : Wrd (K × Cube L) s) :
    point w P i x = point w P j y ↔ chart w ∘ y = chart w ∘ x ∧
      (fun t => wing w (P.masks j t) (y t)) - (fun t => wing w (P.masks i t) (x t)) =
        P.offsets i - P.offsets j := by
  simp only [point, leftAt, rightAt, zero_add, Pi.zero_apply, Pi.add_apply,
    funext_iff, Prod.mk.injEq, Function.comp_apply, Pi.sub_apply,
    sub_eq_sub_iff_add_eq_add, forall_and]
  simp only [eq_comm, add_comm]

theorem pair_eq (i j : Fin m) :
    pairCol (point w (plan w M)) i j =
      (rows w M i j).hist ((plan w M).offsets i - (plan w M).offsets j) := by
  unfold pairCol Duel.hist diff
  rw [sum_comm]
  symm
  refine Fintype.sum_equiv (Radix.all s) _ _ fun y => ?_
  refine Fintype.sum_equiv (Radix.all s) _ _ fun x => ?_
  simp only [rows, key, Radix.code_injective.eq_iff, point_iff, plan_masks]
  unfold side
  split <;> rfl

theorem diagonal (i : Fin m) :
    col (point w (plan w M) i) = ∏ t, col (fun z => (chart w z, wing w (M i t) z)) := by
  rw [← col_words (fun t z => (chart w z, wing w (M i t) z))]
  unfold col
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [point_iff, plan_masks, sub_self, sub_eq_zero]
  simp only [funext_iff, Function.comp_apply,
    Prod.mk.injEq, forall_and, eq_comm]

end Boost.Offset.PlanBuild
