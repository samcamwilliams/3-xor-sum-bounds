/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Wheel.Site

noncomputable section
open Finset
namespace Boost.Turn.Tilt

abbrev Pos := ZMod 7
abbrev Frame := Fin 6

def frameMask : Fin 4 → Frame → ℕ :=
  ![![1,1,1,1,1,1],![3,5,9,3,5,9],![11,13,11,13,11,13],![116,114,116,114,116,114]]

def blue (b : Fin 4) (u : Frame) (p : Pos) : Prop := frameMask b u / 2^p.val % 2 = 1

instance (b : Fin 4) (u : Frame) (p : Pos) : Decidable (blue b u p) := by
  unfold blue
  infer_instance

def overlap (b c : Fin 4) (u v : Frame) (h : Pos) :=
  (univ.filter fun p => blue c v p ∧ blue b u (p+h)).card

def entry : Fin 4 → Fin 4 → ℚ :=
  ![![48/42,54/42,60/42,66/42],![54/42,68/42,84/42,102/42],
    ![60/42,84/42,117/42,153/42],![66/42,102/42,153/42,234/42]]

end Boost.Turn.Tilt
