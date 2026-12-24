/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.Words

noncomputable section
open scoped Classical
namespace Boost.Joint
open Boost.Offset
open Tensor

def miss {L : ℕ} (u : ℕ) (i j : Mask L) :=
  2 ^ (L - min (i \ j).card u + min u (((i \ j).card - L * 2639500000000000000000000000 / 12729798787719999999999997494) / 200))

theorem miss_le {L : ℕ} (u : ℕ) (i j : Mask L) : miss u i j ≤ 2^L := by
  have hcard := Finset.card_le_univ (i \ j)
  rw [Fintype.card_fin] at hcard
  unfold miss
  apply Nat.pow_le_pow_right (by decide)
  omega

def load {L s m : ℕ} (u : ℕ) (M : Fin m → Wrd (Mask L) s) :=
  ∑ i, ∑ j, if i = j then 0 else ∏ t, miss u (M i t) (M j t)

end Boost.Joint
