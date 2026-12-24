/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Curve.Power

noncomputable section
open scoped Classical
namespace Boost.Curve

variable {X Y O E W V : Type}

def star (D : X → Y → O → E → W → ℤ) (a : X × E) (b : O × W × V) (c : Y × E × W × V) : ℤ :=
  if a.2 = c.2.1 ∧ b.2 = c.2.2 then D a.1 c.1 b.1 a.2 b.2.1 else 0

end Boost.Curve
