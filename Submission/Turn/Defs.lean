/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Wheel.Defs
import Submission.Mid.FullMath
import Submission.Turn.Septs
import Mathlib.Data.Nat.Pairing

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Turn
open Mid (Bits)
open Mid.FrameBuild (bits_card)

abbrev RBits (_f d : ℕ) := Septs d.unpair.1 × Bits d.unpair.2

@[simp] theorem rbits_card (f d : ℕ) : card (RBits f d) = 7^d.unpair.1 * 2^d.unpair.2 := by
  rw [Fintype.card_prod, septs_card, bits_card]

abbrev Body (f d : ℕ) := RBits f d × Bits f

structure Rotor (f d h : ℕ) where
  run : Septs h → Body f d → Body f d
  add : ∀ a b w, run (a+b) w = run a (run b w)
  zero : ∀ w, run 0 w = w

variable {f d h : ℕ}

def Rotor.compat (P : Rotor f d h) (x : Septs h) :=
  Finset.univ.image fun w : Body f d => (w.1,(P.run x w).2)

def Rotor.area (P : Rotor f d h) (x : Septs h) := (P.compat x).card

def Rotor.reps (P : Rotor f d h) (r : ℕ) :=
  ∃ rep : Fin r → Body f d, ∀ w, ∃ i k, P.run k (rep i) = w

end Boost.Turn
