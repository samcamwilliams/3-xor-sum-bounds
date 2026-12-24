/- Modified from openai/math for Lean 4.33.1 and the discrete matrix-rank bound. -/
import Submission.OAI.LinearAlgebra.MatrixExponent.Rectangle.CharacterRank
import Submission.OAI.LinearAlgebra.MatrixExponent.Rectangle.Poly

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

theorem discrete_bound (F : Type) [Field F] : DiscreteBound F := by
  intro A B C hA hB hC
  have h₁ : 0 ≤ (A : ℝ) * B := by positivity
  have h₂ : 0 ≤ (A : ℝ) * C := by positivity
  have h₃ : 0 ≤ (B : ℝ) * C := by positivity
  rw [← exponent_extension F (AlgebraicClosure F) h₁ h₂ h₃]
  exact (closed_laws ⟨coeff_discrete character_bound⟩ (AlgebraicClosure F)).discrete A B C hA hB hC

end OAI.LinearAlgebra.MatrixExponent.Rectangle
