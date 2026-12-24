/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Turn.Defs
import Submission.Joint.GraphListPack
import Submission.Strip.Shear
import Submission.Joint.LinearProof
import Submission.Joint.CorrectFast

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell
open Joint Offset Tensor Joint.Correct

variable {X Y Z I : Type} {p a c : ℕ} [Fact p.Prime]

structure Pass (X Y Z : Type) (p a c : ℕ) where
  left : X → Y
  right : X → Z
  kl : Y → ℕ
  kr : Z → ℕ
  vl : Y → Vec p c
  vr : Z → Vec p c
  dl : Y → Vec p a
  dr : Z → Vec p a
  key : ∀ x, kl (left x) = kr (right x)
  inj : ∀ x x', left x = left x' → right x = right x' → x = x'
  glue : ∀ y z, kl y = kr z → ∃ x, left x = y ∧ right x = z

variable (D : Pass X Y Z p a c) (M : Rows p c a)

abbrev Pass.hits := {x : X // D.dl (D.left x) ≠ D.dr (D.right x) ∧
    push M (D.dl (D.left x) - D.dr (D.right x)) = D.vl (D.left x) - D.vr (D.right x)}

def PassGoal : Prop := ∀ {p : ℕ} [Fact p.Prime] {I : Type} {n t a c : I → ℕ} {e : I → Val}
    {X Y Z : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Z i)]
    {fy : Bag Y} {fz : Bag Z} (D : ∀ i, Pass (X i) (Y i) (Z i) p (a i) (c i)),
    Short n a → FastN n e a → Short n c → FastN n e c → (∀ i, 0 < t i) →
    (∀ i, 2^(c i) * card (X i) ≤ p^(c i) * t i) →
    Listed n e t Y fy → Listed n e t Z fz →
    FastN (n ∘ Sigma.fst) (withRow e fy) (fun z => (D z.1).kl z.2) →
    Poly (n ∘ Sigma.fst) (fun z : Σ i, Y i => (D z.1).kl z.2) →
    FastN (n ∘ Sigma.fst) (withRow e fz) (fun z => (D z.1).kr z.2) →
    Poly (n ∘ Sigma.fst) (fun z : Σ i, Z i => (D z.1).kr z.2) →
    FastV (n ∘ Sigma.fst) (withRow e fy) (fun z => (D z.1).vl z.2) →
    FastV (n ∘ Sigma.fst) (withRow e fz) (fun z => (D z.1).vr z.2) →
    FastV (n ∘ Sigma.fst) (withRow e fy) (fun z => (D z.1).dl z.2) →
    FastV (n ∘ Sigma.fst) (withRow e fz) (fun z => (D z.1).dr z.2) →
    ∃ M : ∀ i, Rows p (c i) (a i), Can n e t (fun i => matrix (M i)) ∧
      Listed n (fun i => .pair (e i) (matrix (M i))) t (fun i => (D i).hits (M i))
        (fun i x => .pair (fy i ((D i).left x.val)) (fz i ((D i).right x.val)))

end Boost.Shell
