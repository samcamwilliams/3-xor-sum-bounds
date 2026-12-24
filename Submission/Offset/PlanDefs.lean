/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.Point
import Submission.Offset.ShiftGreedyDefs

noncomputable section
open scoped Classical
namespace Boost.Offset

variable {K H : Type} [AddCommGroup K] [AddCommGroup H] [Fintype K] [Fintype H]
  {L m s : ℕ} (w : Fin L → K × H) (M : Fin m → Wrd (Mask L) s)

namespace PlanBuild

def key (s : ℕ) (u : Fin (Fintype.card (K × Cube L) ^ s)) :=
  Radix.code (chart w ∘ Radix.all s u)

def side (v : Wrd (Mask L) s) (u : Fin (Fintype.card (K × Cube L) ^ s)) : Wrd (K × H) s :=
  fun t => wing w (v t) (Radix.all s u t)

def rows (i j : Fin m) : Duel (K × H) s where
  a := Fintype.card (K × Cube L) ^ s
  b := Fintype.card (K × Cube L) ^ s
  X := key w s
  Y := key w s
  l := side w (M j)
  r := side w (M i)

end PlanBuild

def plan : Plan (K × H) L m s := ⟨M, duelPick (PlanBuild.rows w M)⟩

@[simp] theorem plan_masks : (plan w M).masks = M := rfl

end Boost.Offset
