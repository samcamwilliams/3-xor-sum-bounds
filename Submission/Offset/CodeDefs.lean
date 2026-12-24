/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.Words

noncomputable section
open scoped Classical
namespace Boost.Offset
open Tensor

def miss {L : ℕ} (u : ℕ) (i j : Mask L) := 2 ^ (L - min (i \ j).card u)

def load {L s m : ℕ} (u : ℕ) (M : Fin m → Wrd (Mask L) s) :=
  ∑ i, ∑ j, if i = j then 0 else ∏ t, miss u (M i t) (M j t)

end Boost.Offset
