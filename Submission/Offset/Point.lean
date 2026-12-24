/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.Scatter

noncomputable section
namespace Boost.Offset

variable {K H : Type} [AddCommGroup K] [AddCommGroup H] {L m s : ℕ}

def point (w : Fin L → K × H) (P : Plan (K × H) L m s) (i : Fin m)
    (z : Wrd (K × Cube L) s) : Wrd ((K×H)×(K×H)) s :=
  fun t => (leftAt w 0 z t, rightAt w P 0 i z t)

end Boost.Offset
