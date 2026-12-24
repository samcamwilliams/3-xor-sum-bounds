/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Curve.Star

noncomputable section
open scoped Classical
namespace Boost.Curve

def ribbon {X Y O E W V I : Type} (D : X → Y → O → E → W → I → ℤ)
    (a : (I × X) × E) (b : (I × O) × W × V) (c : Y × E × W × V) : ℤ :=
  if a.1.1 = b.1.1 ∧ a.2 = c.2.1 ∧ b.2 = c.2.2 then
    D a.1.2 c.1 b.1.2 a.2 b.2.1 a.1.1 else 0

end Boost.Curve
