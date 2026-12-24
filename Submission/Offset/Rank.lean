/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic

namespace Boost.Offset

def Cheap {X Y Z : Type} (T : X → Y → Z → ℤ) (r : ℕ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∃ (a : Fin r → X → ℤ) (b : Fin r → Y → ℤ) (c : Z → Fin r → ℤ),
    ∀ x y z, (∑ i, c z i * (a i x * b i y)) = (D : ℤ) * T x y z

end Boost.Offset
