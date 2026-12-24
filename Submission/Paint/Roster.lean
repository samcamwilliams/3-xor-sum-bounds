/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Board

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Paint
open Joint Offset Shell Turn Pocket

variable {G E : Type} [AddCommGroup G] [AddCommGroup E] {f d h t o : ℕ}

class Roster (B : Board G E f d h t o) where
  pass : Body f d → Prop
  seen : Septs h → Body f d → Prop
  view_eq : ∀ a w, seen a (view B.rotor a w) ↔ pass (B.rotor.run a w)
  safe : ∀ u, pass (B.word u)

def SelectedSource (B : Board G E f d h t o) [Roster B] := Roster.pass (B := B)
def Sieve (B : Board G E f d h t o) [Roster B] := Roster.seen (B := B)

structure Thins (B : Board G E f d h t o) [Roster B] (drop : ℕ) : Prop where
  body : card {w // SelectedSource B w} * 2^drop ≤ card (Body f d)
  thin : ∀ a, card {w : B.rotor.compat a // Sieve B a w.val} * 2^drop ≤ B.rotor.area a

end Boost.Paint
