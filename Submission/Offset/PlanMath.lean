/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.PlanCount

noncomputable section
open scoped Classical
open Finset
namespace Boost.Offset

namespace PlanBuild

private theorem density_num (m s a b c d x r : ℕ) (ha : 0 < a)
    (hsize : a ^ (2 * s) ≤ m * b ^ s) (hc : c * a ≤ 32 * b ^ 2)
    (hd : d ≤ m * (32 * b) ^ s) (hx : a ^ s * x ≤ m ^ 2 * c ^ s)
    (hsup : (m * b ^ s) ^ 2 ≤ r * (d + x)) :
    (a * a) ^ s ≤ 2 * 32 ^ s * r := by
  have hpos : 0 < m * b ^ s := lt_of_lt_of_le (Nat.pow_pos ha) hsize
  have hd' : (a * a) ^ s * d ≤ 32 ^ s * (m * b ^ s) ^ 2 := by
    rw [pow_mul, sq a] at hsize
    apply le_trans (Nat.mul_le_mul hsize hd)
    rw [mul_pow]
    exact le_of_eq (by ring)
  have hx' : (a * a) ^ s * x ≤ 32 ^ s * (m * b ^ s) ^ 2 := by
    calc
      _ = a ^ s * (a ^ s * x) := by rw [mul_pow, mul_assoc]
      _ ≤ a ^ s * (m ^ 2 * c ^ s) := Nat.mul_le_mul_left _ hx
      _ = m ^ 2 * (c * a) ^ s := by rw [mul_pow]; ring
      _ ≤ m ^ 2 * (32 * b ^ 2) ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm 2 s, pow_mul]; ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (m * b ^ s) ^ 2 from Nat.pow_pos hpos)
  calc
    _ ≤ (a * a) ^ s * (r * (d + x)) := Nat.mul_le_mul_left _ hsup
    _ = r * ((a * a) ^ s * d + (a * a) ^ s * x) := by rw [mul_left_comm, mul_add]
    _ ≤ r * (32 ^ s * (m * b ^ s) ^ 2 + 32 ^ s * (m * b ^ s) ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hd' hx')
    _ = _ := by ring

end PlanBuild

open PlanBuild

theorem plan_density {K H : Type} [AddCommGroup K] [AddCommGroup H] [Fintype K] [Fintype H]
    {L m s : ℕ} (w : Fin L → K × H) (M : Fin m → Wrd (Mask L) s)
    (hwing : ∀ i t, col (fun z => (chart w z, wing w (M i t) z)) ≤ 32 * Fintype.card (K × Cube L))
    (hchart : col (chart w) * Fintype.card (K × H) ≤ 32 * Fintype.card (K × Cube L) ^ 2)
    (hsize : Fintype.card (K × H) ^ (2 * s) ≤ m * Fintype.card (K × Cube L) ^ s) :
    Fintype.card ((K × H) × (K × H)) ^ s ≤ (2 * 32 ^ s) *
      (univ.image (fun r : Fin m × Wrd (K × Cube L) s => point w (plan w M) r.1 r.2)).card := by
  let f := point w (plan w M)
  have hd : (∑ i, col (f i)) ≤ m * (32 * Fintype.card (K × Cube L)) ^ s := by
    have hd' (i : Fin m) : col (f i) ≤ (32 * Fintype.card (K × Cube L)) ^ s := by
      unfold f
      rw [diagonal]
      apply le_trans (prod_le_pow_card _ _ (32 * Fintype.card (K × Cube L)) (fun t _ => hwing i t))
      rw [card_univ, Fintype.card_fin]
    simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using
      sum_le_card_nsmul univ _ _ (fun i _ => hd' i)
  have hx : Fintype.card (K × H) ^ s * offSum (pairCol f) ≤ m ^ 2 * col (chart w) ^ s := by
    have he : offSum (pairCol f) = duelHits (rows w M) (duelPick (rows w M)) := by
      unfold duelHits
      exact congrArg offSum (funext fun i => funext fun j => pair_eq w M i j)
    rw [he]
    exact (duelPick_spec _).trans (duel_bound w M)
  have hs := PlanBuild.support (fun r : Fin m × Wrd (K × Cube L) s => f r.1 r.2)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, col_split f] at hs
  rw [Fintype.card_prod]
  exact density_num _ _ _ _ _ _ _ _ Fintype.card_pos hsize hchart hd hx hs

end Boost.Offset
