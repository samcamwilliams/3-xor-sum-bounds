/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecificLimits.Normed

namespace Boost.Chord

private def partialAtan (x : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (-1) ^ i * (x ^ (2 * i + 1) / ↑(2 * i + 1))

private theorem partialAtan_bounds (x : ℚ) (hx : 0 ≤ x) (hx' : x < 1) (k : ℕ) :
    (partialAtan x (2 * k) : ℝ) ≤ Real.arctan x ∧
    Real.arctan x ≤ (partialAtan x (2 * k + 1) : ℝ) := by
  have h₀ : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  have h₁ : (x : ℝ) < 1 := by exact_mod_cast hx'
  have anti : Antitone (fun i : ℕ => (x : ℝ) ^ (2 * i + 1) / ↑(2 * i + 1)) := by
    intro i j hij
    refine div_le_div₀ (by positivity) (pow_le_pow_of_le_one h₀ h₁.le (by omega))
      (by positivity) ?_
    exact_mod_cast (show 2 * i + 1 ≤ 2 * j + 1 by omega)
  have series := (Real.hasSum_arctan (x := x) (by rwa [Real.norm_eq_abs, abs_of_nonneg h₀])).tendsto_sum_nat
  simp_rw [mul_div_assoc] at series
  unfold partialAtan
  simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_neg, Rat.cast_one, Rat.cast_pow,
    Rat.cast_div, Rat.cast_natCast] using
    And.intro (anti.alternating_series_le_tendsto series k) (anti.tendsto_le_alternating_series series k)

set_option maxHeartbeats 2000000 in
private theorem machin_bound :
    16 * partialAtan 5⁻¹ (2 * 40 + 1) - 4 * partialAtan 239⁻¹ (2 * 12) ≤
      314159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808652 / 10 ^ 110 := by
  decide +kernel

theorem pi_ceiling : Real.pi ≤
    (314159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808652 : ℝ) / 10 ^ 110 := by
  have upper := (partialAtan_bounds 5⁻¹ (by norm_num) (by norm_num) 40).2
  have lower := (partialAtan_bounds 239⁻¹ (by norm_num) (by norm_num) 12).1
  push_cast at upper lower
  refine le_trans (b := 16 * (partialAtan 5⁻¹ (2 * 40 + 1) : ℝ) -
    4 * (partialAtan 239⁻¹ (2 * 12) : ℝ)) ?_ ?_
  · linarith only [Real.four_mul_arctan_inv_5_sub_arctan_inv_239, upper, lower]
  · have bound := (Rat.cast_le (K := ℝ)).mpr machin_bound
    push_cast at bound
    exact bound

end Boost.Chord
