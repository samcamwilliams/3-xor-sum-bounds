/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Mid.Frame

namespace Boost

abbrev Septs (n : ℕ) := Fin n → ZMod 7

@[simp] theorem septs_card (n : ℕ) : Fintype.card (Septs n) = 7^n := by
  simp [Septs, ZMod.card]

end Boost
