/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Trade.Scale
import Submission.Boost.SearchRows

noncomputable section
open scoped Classical
namespace Boost.Trade
open Boost.Joint

variable {p j d : ℕ} [Fact p.Prime]

def push (G : Rows p j d) (x : Vec p d) : Vec p j := fun i => ∑ t, G i t * x t

def Free (G : Rows p j d) := Function.Surjective (push G)

structure Completion (G : Rows p j d) where
  tail : Vec p d → Vec p (d-j)
  back : Vec p j → Vec p (d-j) → Vec p d
  add : ∀ x y, tail (x+y) = tail x + tail y
  inv : ∀ x, back (push G x) (tail x) = x
  right : ∀ a b, push G (back a b) = a ∧ tail (back a b) = b

def LinearGoal : Prop := ∀ {p : ℕ} [Fact p.Prime] {I : Type} {n d j : I → ℕ} {e : I → Val}
    (G : ∀ i, Rows p (j i) (d i)), Short n d → FastN n e d → MatrixOK n d e j G →
    (∀ x : ∀ i, Vec p (d i), FastV n e x → FastV n e (fun i => push (G i) (x i))) ∧
    Can n e (fun i => p^d i) (fun i => Search.bit (Free (G i))) ∧
    ((∀ i, Free (G i)) → (∀ i, j i ≤ d i) → ∃ (H : ∀ i, Completion (G i)) (env : I → Val),
      Can n e (fun i => p^d i) env ∧ ∀ {J : Type} (u : J → I) {r : J → Val},
      Fast (n ∘ u) r (env ∘ u) →
      (∀ x : ∀ z, Vec p (d (u z)), FastV (n ∘ u) r x →
        FastV (n ∘ u) r (fun z => (H (u z)).tail (x z))) ∧
      (∀ (a : ∀ z, Vec p (j (u z))) (b : ∀ z, Vec p (d (u z)-j (u z))),
        FastV (n ∘ u) r a → FastV (n ∘ u) r b →
        FastV (n ∘ u) r (fun z => (H (u z)).back (a z) (b z))))

end Boost.Trade
