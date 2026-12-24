/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat

namespace Submission

def MMBilinear (i j k r : ℕ) : Prop :=
  ∃ (a : Fin r → Fin i × Fin k → ℚ) (b : Fin r → Fin k × Fin j → ℚ)
    (c : Fin r → Fin i × Fin j → ℚ), ∀ x y z,
    ∑ l : Fin r, a l x * b l y * c l z =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0

def MMIntBilinear (i j k r : ℕ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∃ (a : Fin r → Fin i × Fin k → ℤ) (b : Fin r → Fin k × Fin j → ℤ)
    (c : Fin r → Fin i × Fin j → ℤ), ∀ x y z,
    ∑ l : Fin r, a l x * b l y * c l z =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then (D : ℤ) else 0

end Submission
