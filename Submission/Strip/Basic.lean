/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.Heavy
import Submission.Trade.Heavy
import Submission.Mid.Defs

noncomputable section
open scoped Classical
open Finset Fintype
namespace Boost.Strip
open Offset Joint Mid

def CodeGoal : Prop := ∀ (a b : ℕ) {I : Type} {n s : I → ℕ} {e : I → Val}
    (fee : ∀ i, Wrd (Bits a) (s i) → Wrd (Bits b) (s i) → ℕ),
    Short n s → FastN n e s → Poly n (fun i => ∑ x, ∑ y, fee i x y) →
    (∀ {J : Type} (u : J → I) {env : J → Val} (x : ∀ j, Wrd (Bits a) (s (u j)))
      (y : ∀ j, Wrd (Bits b) (s (u j))), Fast (n ∘ u) env (e ∘ u) → FastV (n ∘ u) env x →
      FastV (n ∘ u) env y → FastN (n ∘ u) env (fun j => fee (u j) (x j) (y j))) →
    ∃ (d : I → Val) (f : ∀ i, Wrd (Bits a) (s i) → Wrd (Bits b) (s i)),
      Can n e (fun i => (2^(a+b))^(2*s i)) d ∧ Fast n d e ∧
      (∀ i u v, f i (u+v) = f i u + f i v) ∧
      (∀ i, (2^b)^(s i) * (∑ x, if x = 0 then 0 else fee i x (f i x)) ≤ ∑ x, ∑ y, fee i x y) ∧
      ∀ {J : Type} (u : J → I) {env : J → Val} (x : ∀ j, Wrd (Bits a) (s (u j))),
        Fast (n ∘ u) env (d ∘ u) → FastV (n ∘ u) env x → FastV (n ∘ u) env (fun j => f (u j) (x j))

variable {p c d j : ℕ} [Fact p.Prime]

def front (j : ℕ) (x : Vec p c) : Vec p j := fun i => if h : i.val < c then x ⟨i.val,h⟩ else 0

def assess {X : Type} [Fintype X] (w : X → ℕ) (a : X → Vec p d) (b : X → Vec p c)
    (R : Rows p j d) := ∑ x, if push R (a x) = front j (b x) then w x else 0

def ShearGoal : Prop := ∀ {p : ℕ} [Fact p.Prime] {I : Type} {n d c time : I → ℕ} {e : I → Val}
    {X : I → Type} [∀ i, Fintype (X i)] (w : ∀ i, X i → ℕ) (a : ∀ i, X i → Vec p (d i))
    (b : ∀ i, X i → Vec p (c i)), (∀ i x, a i x ≠ 0) → Short n d → FastN n e d →
    Short n c → FastN n e c → (∀ i, 0 < time i) → Poly n (fun i => ∑ x, w i x) →
    (∀ {J : Type} (u : J → I) {env : J → Val} {j : J → ℕ} (R : ∀ z, Rows p (j z) (d (u z))),
      Fast (n ∘ u) env (e ∘ u) → MatrixOK (n ∘ u) (d ∘ u) env j R → (∀ z, j z ≤ c (u z)) →
      Can (n ∘ u) env (time ∘ u) (fun z => .nat (assess (w (u z)) (a (u z)) (b (u z)) (R z)))) →
    ∃ R : ∀ i, Rows p (c i) (d i), Can n e time (fun i => matrix (R i)) ∧
      ∀ i, p ^ c i * assess (w i) (a i) (b i) (R i) ≤ 2 ^ c i * ∑ x, w i x

abbrev Ties {X A B : Type} (x : X → Vec p d) (a : A → Vec p d) (b : B → Vec p d) :=
  {q : X × A × B // a q.2.1 + b q.2.2 = x q.1}

def links {I : Type} {d : I → ℕ} {X A B : I → Type} (x : ∀ i, X i → Vec p (d i))
    (a : ∀ i, A i → Vec p (d i)) (b : ∀ i, B i → Vec p (d i)) (fx : Bag X) (fa : Bag A) (fb : Bag B) :
    Bag (fun i => Ties (x i) (a i) (b i)) := fun i q => .pair (fx i q.val.1) (.pair (fa i q.val.2.1) (fb i q.val.2.2))

def TestGoal : Prop := ∀ {p : ℕ} [Fact p.Prime] {I : Type} {n d t : I → ℕ} {e : I → Val}
    {X A B : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {fx : Bag X} {fa : Bag A} {fb : Bag B} (x : ∀ i, X i → Vec p (d i)) (a : ∀ i, A i → Vec p (d i))
    (b : ∀ i, B i → Vec p (d i)), Short n d → FastN n e d →
    Listed n e t X fx → Listed n e t A fa → Listed n e t B fb →
    FastV (n ∘ Sigma.fst) (withRow e fx) (fun z => x z.1 z.2) →
    FastV (n ∘ Sigma.fst) (withRow e fa) (fun z => a z.1 z.2) →
    FastV (n ∘ Sigma.fst) (withRow e fb) (fun z => b z.1 z.2) →
    ((∀ i, (2*p)^d i ≤ t i) → Can n e t (fun i => .nat (card (Ties (x i) (a i) (b i))))) ∧
    ((∀ i, card (A i) * card (B i) ≤ t i) → Listed n e (fun i => t i + card (Ties (x i) (a i) (b i)))
      (fun i => Ties (x i) (a i) (b i)) (links x a b fx fa fb))

def NetGoal : Prop := ∀ [Trade.Tariff], Trade.HeavyGoal → ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime] {I : Type}
    {n d s : I → ℕ} {e : I → Val} {X A B : I → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {fx : Bag X} {fa : Bag A} {fb : Bag B} (x : ∀ i, X i → Vec p (d i)) (a : ∀ i, A i → Vec p (d i))
    (b : ∀ i, B i → Vec p (d i)), Short n d → FastN n e d → Short n s → FastN n e s →
    (∀ i, powerM ≤ s i) → (∀ i, card (A i) ≤ p^(leftN*s i)) → (∀ i, card (B i) ≤ p^(rightN*s i)) →
    (∀ i, card (A i) * card (B i) ≤ p^(spanN*s i)) → (∀ i, card (X i) ≤ Trade.capT p Trade.baseK (s i)) →
    Listed n e (fun i => Trade.heavyTime p (s i)) X fx → Listed n e (fun i => Trade.heavyTime p (s i)) A fa →
    Listed n e (fun i => Trade.heavyTime p (s i)) B fb →
    FastV (n ∘ Sigma.fst) (withRow e fx) (fun z => x z.1 z.2) →
    FastV (n ∘ Sigma.fst) (withRow e fa) (fun z => a z.1 z.2) →
    FastV (n ∘ Sigma.fst) (withRow e fb) (fun z => b z.1 z.2) →
    Listed n e (fun i => Trade.outTime p (s i) (card (Ties (x i) (a i) (b i))))
      (fun i => Ties (x i) (a i) (b i)) (links x a b fx fa fb)

end Boost.Strip
