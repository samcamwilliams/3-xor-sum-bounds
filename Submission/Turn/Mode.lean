/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Turn.Defs
import Submission.Offset.Tilt

namespace Boost.Turn.Four

abbrev Shape (m r : ℕ) := {s : Finset (Fin m) // s.card = r}

theorem mode (n : ℕ) : (1 : ℚ) ≤ (5050*n+1 : ℚ) *
    (Fintype.card (Shape (5050*n) (1380*n)) : ℚ) *
    (367/505 : ℚ)^(3670*n) * (138/505 : ℚ)^(1380*n) := by
  have h := Offset.mask_tilt_choose_lb (show 505 = 138 + 367 by rfl)
    (by decide) (10*n)
  simp only [← Nat.mul_assoc, Nat.reduceMul] at h
  have hq := (Nat.cast_le (α := ℚ)).mpr h
  push_cast at hq
  unfold Shape
  rw [Fintype.card_finset_len, Fintype.card_fin, div_pow, div_pow,
    mul_assoc _ (_ / _) (_ / _), div_mul_div_comm, ← mul_div_assoc, ← pow_add,
    show 3670*n + 1380*n = 5050*n by omega, le_div_iff₀ (by positivity), one_mul]
  exact hq.trans_eq (by ac_rfl)

end Boost.Turn.Four
