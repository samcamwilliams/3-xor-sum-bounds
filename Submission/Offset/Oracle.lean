/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.Words

namespace Boost.Offset

def Oracle (G E C : Type) [AddCommGroup G] [AddCommGroup C] [Fintype G] [Fintype E] [Fintype C]
    (b : ℕ) : Prop :=
  ∀ {I : Type} {n s : I → ℕ} {e : I → Val} (D : ∀ i, Job G E C (s i)),
    Short n s → FastN n e s → JobOK n e D →
    ∃ d, Can n e (fun i => b ^ s i) d ∧ TableOK n d (fun i x y => .num ((D i).count x y))

end Boost.Offset
