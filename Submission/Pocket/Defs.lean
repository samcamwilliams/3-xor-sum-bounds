/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Turn.Defs

noncomputable section
open scoped Classical
namespace Boost.Pocket
open Turn
open Mid (Bits)

variable {H U : Type} [AddCommGroup H] [AddCommGroup U] {f d h : ℕ}

def view (P : Rotor f d h) (a : Septs h) (w : Body f d) : Body f d :=
  (w.1, (P.run a w).2)

structure Separate (P : Rotor f d h) (R : RBits f d → H × U) (t : ℕ) where
  tag : RBits f d → Septs t
  mask : Septs h → Body f d → Bits f
  unit : Septs h → Septs t → Bits f → H × U
  base : Septs h → Body f d → H × U
  split : ∀ a w, R (P.run a w).1 = unit a (tag w.1) (mask a w) + base a (view P a w)
  inj : ∀ a w v, mask a w = mask a v → view P a w = view P a v → w = v
  glue : ∀ a w v, tag w.1 = tag v.1 → ∃ z, mask a z = mask a w ∧ view P a z = view P a v

end Boost.Pocket
