/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.Heavy
import Submission.Joint.Auction
import Submission.Joint.Frequency

noncomputable section
open scoped Classical
namespace Boost.Joint
open Offset

abbrev Blocks (p r s : ℕ) := Wrd (Vec p r) s

def view {p c s : ℕ} [Fact p.Prime] (d : ℕ) (z : Blocks p c s) : Blocks p d s :=
  fun i j => if h : j.val < c then z i ⟨j.val,h⟩ else 0

structure GraphSize (p r c d l : ℕ) : Prop where
  many : powerM ≤ l
  proj : d ≤ c
  conv : (2*p)^(r+d) ≤ heavyTime p l

structure Graph (p r c s : ℕ) (X A B : Type) where
  a : X → Blocks p r s
  f : X → Blocks p c s
  i : A → Blocks p r s
  g : A → Blocks p c s
  j : B → Blocks p r s
  h : B → Blocks p c s

variable {I X A B : Type} {p r c s : ℕ} [Fact p.Prime]

def Graph.diff (D : Graph p r c s X A B) (x : X) (y : A) (z : B) :=
  D.f x + D.g y + D.h z

def Graph.fee [Fintype X] [Fintype A] [Fintype B] (D : Graph p r c s X A B) (d : ℕ) (z : Blocks p c s) :=
  ∑ x, ∑ a, ∑ b, if D.i a + D.j b = D.a x ∧ view d (D.diff x a b) = view d z then 1 else (0 : ℕ)

abbrev Graph.rows (D : Graph p r c s X A B) (z : Blocks p c s) :=
  {q : X × A × B // D.i q.2.1 + D.j q.2.2 = D.a q.1 ∧ D.diff q.1 q.2.1 q.2.2 = z}

structure GraphOK (n : I → ℕ) (e : I → Val) {s : I → ℕ} {X A B : I → Type}
    (bx : Bag X) (ba : Bag A) (bb : Bag B) (D : ∀ i, Graph p r c (s i) (X i) (A i) (B i)) : Prop where
  a : FastV (n ∘ Sigma.fst) (withRow e bx) (fun u => (D u.1).a u.2)
  f : FastV (n ∘ Sigma.fst) (withRow e bx) (fun u => (D u.1).f u.2)
  i : FastV (n ∘ Sigma.fst) (withRow e ba) (fun u => (D u.1).i u.2)
  g : FastV (n ∘ Sigma.fst) (withRow e ba) (fun u => (D u.1).g u.2)
  j : FastV (n ∘ Sigma.fst) (withRow e bb) (fun u => (D u.1).j u.2)
  h : FastV (n ∘ Sigma.fst) (withRow e bb) (fun u => (D u.1).h u.2)

def GraphMassGoal : Prop := ∀ {p r c d l : ℕ} [Fact p.Prime], GraphSize p r c d l →
    ∀ {I : Type} {n s : I → ℕ} {e : I → Val} {X A B : I → Type}
      [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
      {bx : Bag X} {ba : Bag A} {bb : Bag B} (D : ∀ i, Graph p r c (s i) (X i) (A i) (B i)),
    Short n s → FastN n e s → (∀ i, 0 < s i) → (∀ i, Fintype.card (X i) ≤ capT p baseK (l*s i)) →
    (∀ i, Fintype.card (A i) ≤ p^(leftN*(l*s i))) → (∀ i, Fintype.card (B i) ≤ p^(rightN*(l*s i))) →
    Listed n e (fun i => heavyTime p (l*s i)) X bx → Listed n e (fun i => heavyTime p (l*s i)) A ba →
    Listed n e (fun i => heavyTime p (l*s i)) B bb → GraphOK n e bx ba bb D →
    MassOK n e (fun i => heavyTime p (l*s i)) (fun i => (D i).fee d)

def GraphListGoal : Prop := ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime] {r c d l : ℕ},
    GraphSize p r c d l →
    ∀ {I : Type} {n s : I → ℕ} {e : I → Val} {X A B : I → Type}
      [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
      {bx : Bag X} {ba : Bag A} {bb : Bag B} (D : ∀ i, Graph p r c (s i) (X i) (A i) (B i)) (z : ∀ i, Blocks p c (s i)),
    Short n s → FastN n e s → (∀ i, 0 < s i) → (∀ i, Fintype.card (X i) ≤ capT p baseK (l*s i)) →
    (∀ i, Fintype.card (A i) ≤ p^(leftN*(l*s i))) → (∀ i, Fintype.card (B i) ≤ p^(rightN*(l*s i))) →
    Listed n e (fun i => heavyTime p (l*s i)) X bx → Listed n e (fun i => heavyTime p (l*s i)) A ba →
    Listed n e (fun i => heavyTime p (l*s i)) B bb → GraphOK n e bx ba bb D → FastV n e z →
    Listed n e (fun i => outTime p (l*s i) (Fintype.card ((D i).rows (z i))))
      (fun i => (D i).rows (z i)) (fun i q => .pair (bx i q.val.1) (.pair (ba i q.val.2.1) (bb i q.val.2.2)))

end Boost.Joint
