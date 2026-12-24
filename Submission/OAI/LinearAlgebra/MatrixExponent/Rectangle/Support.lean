/- Modified from openai/math for Lean 4.33.1 and the discrete matrix-rank bound. -/
import Submission.OAI.LinearAlgebra.MatrixExponent.FieldExtension
import Submission.OAI.LinearAlgebra.MatrixExponent.Spectrum.Comparison

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Filter

theorem price_gap {s t : ℝ} (hs : 0 ≤ s) (hlt : s < t) :
    ∃ n r : ℕ, 2 ≤ n ∧ 8 * (n : ℝ) ^ s < r ∧ (r : ℝ) < (n : ℝ) ^ t := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (t - s)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hp⟩ := ((eventually_ge_atTop 2).and (ht.eventually_gt_atTop 10)).exists
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h₁ := Real.one_le_rpow hn₁ hs
  refine ⟨n, ⌈9 * (n : ℝ) ^ s⌉₊, hn, (lt_of_lt_of_le (by linarith) (Nat.le_ceil _)), ?_⟩
  calc
    _ < 9 * (n : ℝ) ^ s + 1 := Nat.ceil_lt_add_one (by positivity)
    _ ≤ 10 * (n : ℝ) ^ s := by linarith
    _ < (n : ℝ) ^ (t - s) * (n : ℝ) ^ s := mul_lt_mul_of_pos_right hp (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity), sub_add_cancel]

end OAI.LinearAlgebra.MatrixExponent.Rectangle
