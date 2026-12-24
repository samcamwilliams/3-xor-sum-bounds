/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Lock.Score

noncomputable section
open scoped Classical
namespace Boost.Lock
open Joint (Vec)
open Fintype (card)

set_option exponentiation.threshold 5000

private abbrev Piece {T : Type} [Fintype T] (x : T → ZMod 2) :=
  {y : T → ZMod 2 // weight y = weight x}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private lemma smallBound (k j : ℕ) (hj : j ≤ k) (hi : k ≤ 6) :
    k.choose j ^ 1000 ≤ 2 ^ charge k j := by
  interval_cases k <;> interval_cases j <;> decide

private lemma fiberBound {T : Type} [Fintype T] [DecidableEq T]
    (hi : card T ≤ 6) (x : T → ZMod 2) :
    card (Piece x) ^ 1000 ≤ 2 ^ pointCost x :=
  (Nat.pow_le_pow_left (weight_card (weight x)) _).trans (smallBound _ _ (weight_le x) hi)

private lemma readWeight {T : Type} [Fintype T] {p : ℕ} [Fact p.Prime]
    (hp : 7 ≤ p) (hi : card T ≤ 6) (x : T → ZMod 2) :
    (∑ j, if x j = 0 then (0 : ZMod p) else 1).val = weight x := by
  have h := weight_le x
  have he : (∑ j, if x j = 0 then (0 : ZMod p) else 1) = (weight x : ZMod p) := by
    simp [weight, Finset.card_filter, Nat.cast_ite, ite_not]
  rw [he, ZMod.val_natCast_of_lt (by omega : weight x < p)]

set_option maxHeartbeats 600000 in
theorem countBound {M S : Type} [Fintype M] [Fintype S] {p u d : ℕ} [Fact p.Prime]
    (hp : 7 ≤ p) (idx : M → S) (size : ∀ i, card {x // idx x = i} ≤ 6)
    (hscore : 2^card M ≤ card {x // typical idx d x} * 2^20) (bound : u+20 ≤ d) :
    let X := {x // typical idx d x}
    let cnt (x : M → ZMod 2) (i : S) : ZMod p :=
      ∑ j : {j // idx j = i}, if x j.val = 0 then 0 else 1
    card {w : X × X // cnt w.1.val = cnt w.2.val} * 2^u ≤ (card X)^2 := by
  intro X cnt
  let T (i : S) := {j // idx j = i}
  let C := {w : X × X // cnt w.1.val = cnt w.2.val}
  let res (x : M → ZMod 2) (i : S) : T i → ZMod 2 := fun j => x j.val
  let Y (x : X) := ∀ i : S, Piece (res x.val i)
  have hw (x : M → ZMod 2) (i : S) : (cnt x i).val = weight (res x i) :=
    readWeight hp (size i) (res x i)
  let splitPair (w : C) : Σ x : X, Y x :=
    ⟨w.val.1,fun i => ⟨res w.val.2.val i,by rw [← hw, ← hw, w.property]⟩⟩
  have inj : Function.Injective splitPair := by
    intro u v huv
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Sigma.fst huv
    · apply Subtype.ext
      funext j
      exact congrArg (fun w : Σ x : X, Y x => (w.snd (idx j)).val ⟨j, rfl⟩) huv
  have upper := Fintype.card_le_of_injective splitPair inj
  rw [Fintype.card_sigma] at upper
  have each (x : X) : card (Y x) * 2^u ≤ card X := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^20 by decide)
    refine le_trans ?_ hscore
    apply (Nat.pow_le_pow_iff_left (by decide : 1000 ≠ 0)).mp
    have hb := Finset.prod_le_prod' (s := Finset.univ) fun i _ =>
      fiberBound (size i) (res x.val i)
    rw [Finset.prod_pow,Finset.prod_pow_eq_pow_sum] at hb
    change _ ≤ 2 ^ cost idx x.val at hb
    unfold Y
    rw [mul_assoc,← pow_add, mul_pow, ← pow_mul, ← pow_mul, Fintype.card_pi]
    refine (Nat.mul_le_mul_right _ hb).trans ?_
    rw [← pow_add]
    have ht : cost idx x.val + 1000*d ≤ 1000*card M := x.property
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine (Nat.mul_le_mul_right (2^u) upper).trans ?_
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun x _ => each x) ?_
  simp [sq]

end Boost.Lock
