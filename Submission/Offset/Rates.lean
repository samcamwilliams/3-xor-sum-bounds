/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.Plan
import Submission.Offset.Code
import Submission.Offset.Dense
import Submission.Offset.Translate
import Submission.Offset.Oracle

noncomputable section
open scoped Classical
namespace Boost.Offset
open Fintype (card)

structure Rates (K H E C : Type) [Fintype K] [Fintype H] [Fintype E] [Fintype C]
    [AddCommGroup C] [DecidableEq C] (L cap B M T q r R : ℕ) : Prop where
  mass : card (K × H) ^ 2 ≤ M * card (K × Cube L)
  points : M * card (K × Cube L) ≤ T
  pairs : M ^ 2 ≤ T
  code : M ^ 4 ≤ T
  offsets : M ^ 2 * card (K × Cube L) ≤ T
  small : M ^ 2 * (card K * card H * 2^cap * card E) ≤ T
  large : M ^ 2 * B * (card K * card E) ≤ T
  hits : M ^ 2 * (card K * 2^L * card E) ≤ card C * T
  scatter : M * card (Cube L × E) ≤ T
  x : card (Dense.X K H E C) ≤ T
  y : card (Dense.Y L E C) ≤ T
  z : card (Dense.Z K L C) ≤ T
  rank : 2 * card H * r * R ≤ T
  mm : Submission.MMIntBilinear (card K) q (card E) r
  chunks : card (Cube L) ≤ card H * q
  color : Cheap (fun x y z : C => if x + y = z then 1 else 0) R
  rp : 0 < r
  Rp : 0 < R

structure Scheme {K H : Type} [Fintype K] [Fintype H] [AddCommGroup K] [AddCommGroup H]
    {L : ℕ} (w : Fin L → K × H) (S : Finset (Mask L)) (cap B : ℕ) : Prop where
  ne : S.Nonempty
  sz : ∀ i ∈ S, ∀ j ∈ S, i.card = j.card
  row : ∀ i ∈ S, ∑ j ∈ S, miss cap i j ≤ S.card * B
  colAll : col (chart w) * card (K × H) ≤ 32 * card (K × Cube L) ^ 2
  colWing : ∀ i ∈ S, col (fun z => (chart w z, wing w i z)) ≤ 32 * card (K × Cube L)

variable {K H E C : Type} [Fintype K] [Fintype H] [Fintype E] [Fintype C]
    [AddCommGroup C] [DecidableEq C] {L cap B M T q r R : ℕ}
    (h : Rates K H E C L cap B M T q r R)

namespace Rates

include h

theorem full (s : ℕ) : card ((K × H) × (K × H)) ^ s ≤ T ^ s := by
  rw [Fintype.card_prod,← sq]
  exact Nat.pow_le_pow_left (h.mass.trans h.points) s

theorem size (s : ℕ) : card (K × H) ^ (2*s) ≤ M^s * card (K × Cube L) ^ s := by
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left h.mass s

theorem grid (s : ℕ) : M^s * card (K × Cube L) ^ s ≤ T ^ s := by
  rw [← mul_pow]
  exact Nat.pow_le_pow_left h.points s

theorem grid_sq (s : ℕ) : (M^s)^2 * card (K × Cube L) ^ s ≤ T ^ s := by
  rw [pow_right_comm,← mul_pow]
  exact Nat.pow_le_pow_left h.offsets s

theorem square (s : ℕ) : (M^s)^2 ≤ T^s := by
  rw [pow_right_comm]
  exact Nat.pow_le_pow_left h.pairs s

theorem fourth (s : ℕ) : (M^s)^4 ≤ T^s := by
  rw [pow_right_comm]
  exact Nat.pow_le_pow_left h.code s

theorem insert (s : ℕ) : M ^ s * card (Cube L × E) ^ s ≤ T ^ s := by
  rw [← mul_pow]
  exact Nat.pow_le_pow_left h.scatter s

theorem first (s : ℕ) : (M^s)^2 * (card K * card H * 2^cap * card E)^s ≤ T^s := by
  rw [pow_right_comm,← mul_pow]
  exact Nat.pow_le_pow_left h.small s

theorem second (s : ℕ) : (M^s)^2 * B^s * (card K * card E)^s ≤ T^s := by
  rw [pow_right_comm,← mul_pow,← mul_pow]
  exact Nat.pow_le_pow_left h.large s

theorem exceptions (s : ℕ) : (M^s)^2 * (card K * 2^L * card E)^s ≤ card C ^ s * T^s := by
  rw [pow_right_comm,← mul_pow,← mul_pow]
  exact Nat.pow_le_pow_left h.hits s

theorem dense (s : ℕ) : bilinCost (Dense.X K H E C) (Dense.Y L E C) (Dense.Z K L C)
    (Fin (2 * card H * r * R)) s ≤ T ^ s := by
  simp only [bilinCost,Fintype.card_fin]
  exact max_le (max_le (Nat.pow_le_pow_left h.x _) (Nat.pow_le_pow_left h.y _))
    (max_le (Nat.pow_le_pow_left h.z _) (Nat.pow_le_pow_left h.rank _))

end Rates

end Boost.Offset
