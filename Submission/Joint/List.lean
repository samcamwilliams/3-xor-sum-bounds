/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.Join
import Submission.Offset.Words

noncomputable section
open scoped Classical
open Finset
namespace Boost.Joint

abbrev Bag {I : Type} (X : I → Type) := ∀ i, X i → Val
abbrev sizeOfBag {I : Type} (X : I → Type) [∀ i, Fintype (X i)] := fun i => Fintype.card (X i)

variable {I : Type} {X : I → Type}

def withRow (e : I → Val) (f : Bag X) (z : Σ i, X i) := Val.pair (e z.1) (f z.1 z.2)

structure Listed (n : I → ℕ) (e : I → Val) (t : I → ℕ) (X : I → Type) [∀ i, Fintype (X i)]
    (f : Bag X) : Prop where
  poly : Poly n (sizeOfBag X)
  size : Within n (sizeOfBag X) t
  build : ∃ r : ∀ i, Fin (Fintype.card (X i)) ≃ X i,
    Can n e t (fun i => .pair (.nat (Fintype.card (X i))) (.tab fun j => f i (r i j)))

def Pairs (X Y : Type) (x : X → ℕ) (y : Y → ℕ) := {z : X × Y // x z.1 = y z.2}

end Boost.Joint
