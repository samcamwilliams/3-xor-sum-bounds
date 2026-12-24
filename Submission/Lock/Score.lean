/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Lock.Pivot

noncomputable section
open scoped Classical
namespace Boost.Lock
open Fintype (card)

def avg : ℕ → ℕ
  | 2 => 16000
  | 3 => 38040
  | 4 => 63020
  | 5 => 89660
  | 6 => 138304
  | _ => 0

def Small {M S : Type} [Fintype M] [Fintype S] [DecidableEq S] (idx : M → S) (n : ℕ) : Prop :=
  (∀ i, card {x // idx x = i} ≤ 6) ∧
    (∑ i, avg (card {x // idx x = i})) + 32000*(20380*n) ≤ 32000*card M

def charge (k j : ℕ) : ℕ :=
  match k, min j (k-j) with
  | 2, 1 => 1000
  | 3, 1 => 1585
  | 4, 1 => 2000
  | 4, 2 => 2585
  | 5, 1 => 2322
  | 5, 2 => 3322
  | 6, _ => 4322
  | _, _ => 0

def weight {T : Type} [Fintype T] (x : T → ZMod 2) : ℕ :=
  (Finset.univ.filter fun j => x j ≠ 0).card

lemma weight_le {T : Type} [Fintype T] (x : T → ZMod 2) : weight x ≤ card T :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

lemma weight_card {T : Type} [Fintype T] [DecidableEq T] (j : ℕ) :
    card {x : T → ZMod 2 // weight x = j} ≤ (card T).choose j := by
  rw [← Fintype.card_finset_len]
  refine Fintype.card_le_of_injective (fun x => ⟨Finset.univ.filter fun i => x.val i ≠ 0,
    x.property⟩) ?_
  intro x y he
  apply Subtype.ext
  funext i
  have hi := congrArg (fun s : {s : Finset T // s.card = j} => i ∈ s.val) he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact (show ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b by decide) _ _ (Iff.of_eq hi)

def pointCost {T : Type} [Fintype T] (x : T → ZMod 2) : ℕ := charge (card T) (weight x)

def cost {M S : Type} [Fintype M] [Fintype S] (idx : M → S) (x : M → ZMod 2) : ℕ :=
  ∑ i, pointCost (T := {j // idx j = i}) (fun j => x j.val)

def typical {M S : Type} [Fintype M] [Fintype S] (idx : M → S) (d : ℕ) (x : M → ZMod 2) : Prop :=
  cost idx x + 1000*d ≤ 1000*card M

set_option maxRecDepth 4000 in
private theorem meanNumerical (k : ℕ) (hk : k ≤ 6) :
    32 * (∑ j ∈ Finset.range (k+1), k.choose j * charge k j) = 2^k * avg k := by
  interval_cases k <;> decide

private theorem pointMean {T : Type} [Fintype T] [DecidableEq T] (size : card T ≤ 6) :
    32 * (∑ x : T → ZMod 2, pointCost x) ≤ card (T → ZMod 2) * avg (card T) := by
  have hw (x : T → ZMod 2) (_ : x ∈ Finset.univ) : weight x ∈ Finset.range (card T+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le x))
  rw [Fintype.card_fun, ZMod.card, ← meanNumerical _ size]
  unfold pointCost
  rw [← Finset.sum_fiberwise_of_maps_to' hw (charge (card T))]
  apply Nat.mul_le_mul_left
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_const, smul_eq_mul, ← Fintype.card_subtype]
  exact Nat.mul_le_mul_right _ (weight_card j)

private theorem fiberMean {M : Type} [Fintype M] (q : M → Prop) [DecidablePred q]
    (size : card {j // q j} ≤ 6) :
    32 * (∑ x : M → ZMod 2, pointCost (T := {j // q j}) (fun j => x j.val)) ≤
      card (M → ZMod 2) * avg (card {j // q j}) := by
  let e : (M → ZMod 2) ≃ ({j // q j} → ZMod 2) × ({j // ¬q j} → ZMod 2) :=
    ((Equiv.sumCompl q).symm.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have he : (∑ x : M → ZMod 2, pointCost (T := {j // q j}) (fun j => x j.val)) =
      ∑ xy : ({j // q j} → ZMod 2) × ({j // ¬q j} → ZMod 2), pointCost xy.1 :=
    Equiv.sum_comp e (fun xy => pointCost xy.1)
  rw [Fintype.card_congr e, Fintype.card_prod, he, Fintype.sum_prod_type_right]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have h := Nat.mul_le_mul_left (card ({j // ¬q j} → ZMod 2)) (pointMean size)
  convert h using 1 <;> ring

set_option maxHeartbeats 500000 in
theorem score {M S : Type} [Fintype M] [Fintype S] {n d : ℕ} (idx : M → S)
    (size : ∀ i, card {x // idx x = i} ≤ 6) (cap : card M ≤ 75006*n)
    (pay : (∑ i, avg (card {x // idx x = i})) + 32000*(d+n) ≤ 32000*card M) :
    2^card M ≤ card {x // typical idx d x} * 2^20 := by
  let N := card (M → ZMod 2)
  let A := ∑ i, avg (card {x // idx x = i})
  have mean : 32 * (∑ x, cost idx x) ≤ N * A := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => fiberMean (fun j => idx j = i) (size i)
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at h
    exact h
  change A + _ ≤ _ at pay
  have bound : (∑ _ : M → ZMod 2, (A + (32000*n+1))) ≤
      ∑ x : M → ZMod 2, (32 * cost idx x + (if typical idx d x then 2^20 * (32000*n+1) else 0)) := by
    refine Finset.sum_le_sum fun x _ => ?_
    split <;> unfold typical at * <;> omega
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
    ← Fintype.card_subtype, mul_add] at bound
  rw [show 2 ^ card M = N by simp [N, ZMod.card]]
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (32000*n))
  rw [mul_assoc]
  exact Nat.le_of_add_le_add_left (bound.trans (Nat.add_le_add_right mean _))

end Boost.Lock
