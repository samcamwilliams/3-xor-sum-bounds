/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.Whole

noncomputable section
open scoped Classical
namespace Boost.Joint
open Offset

structure Quote (C : Type) (s : ℕ) where
  hist : Wrd C s → ℕ
  work : ℕ

variable {C I : Type} [Fintype C]

structure QuoteOK (n : I → ℕ) (e : I → Val) {s : I → ℕ} (Q : ∀ i, Quote C (s i)) : Prop where
  poly : Poly n (fun i => ∑ z, (Q i).hist z)
  cost : MassOK n e (fun i => (Q i).work) (fun i => (Q i).hist)

def OffersOK (n : I → ℕ) (e : I → Val) {m s : I → ℕ}
    (R : ∀ i, Fin (m i) → Fin (m i) → Quote C (s i)) : Prop :=
  ∀ {J : Type} (p : J → I) {d : J → Val} (i j : ∀ z, Fin (m (p z))),
    Fast (n ∘ p) d (e ∘ p) → FastN (n ∘ p) d (fun z => (i z).val) →
    FastN (n ∘ p) d (fun z => (j z).val) → QuoteOK (n ∘ p) d (fun z => R (p z) (i z) (j z))

variable {m s : ℕ} (R : Fin m → Fin m → Quote C s)

def bidWork := offSum fun i j => (R i j).work
def bidMass := offSum fun i j => ∑ z, (R i j).hist z
def bidHits [Sub C] (δ : Fin m → Wrd C s) := offSum fun i j => (R i j).hist (δ i - δ j)

def AuctionGoal : Prop := ∀ {C I : Type} [Fintype C] [AddCommGroup C]
    {n m s : I → ℕ} {e : I → Val} (R : ∀ i, Fin (m i) → Fin (m i) → Quote C (s i)),
    Short n s → FastN n e s → Poly n m → FastN n e m → OffersOK n e R →
    ∃ δ : ∀ i, Fin (m i) → Wrd C (s i),
      Can n e (fun i => m i ^ 2 + bidWork (R i)) (fun i => Val.tab fun j => vec (δ i j)) ∧
      ∀ i, Fintype.card C ^ s i * bidHits (R i) (δ i) ≤ bidMass (R i)

end Boost.Joint
