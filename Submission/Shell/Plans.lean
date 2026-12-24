/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Weights
import Submission.Curve.Power
import Submission.Joint.Whole

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell
open Joint Offset Tensor

abbrev Port (G E C : Type) := (G × E) × C

variable {G E C O I : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup C]
  {f d h t o J b k r s : ℕ}

def gate (P : Trip G E k → O → Prop)
    (x y : Wrd (Port G E C) k) (z : O × Wrd C k) : ℤ :=
  if P (fun j => (((x j).1.1,(x j).1.2 - (y j).1.2),(y j).1.1)) z.1 ∧
      (fun j => (x j).2 + (y j).2) = z.2 then 1 else 0

structure Panel (B : Board G E f d h t o) (L : Flag h J) (b k : ℕ) (O : Type) where
  accept : Trip G E k → O → Prop
  key : Wrd (Fin (J+1)) k → Trip G E k → O
  spec : ∀ a, degree a ≤ (b+1)*k + J → ∀ u v,
    accept v (key a u) ↔ ∀ j, B.atSlot L (a j) (v j) = B.atSlot L (a j) (u j)

variable [Fintype G] [Fintype E] [Fintype C]

def Read (n s : I → ℕ) (e : I → Val) (q : ∀ i, Trip G E (s i) → ℤ) : Prop :=
  ∀ {Y : Type} (p : Y → I) {env : Y → Val} (x : ∀ j, Trip G E (s (p j))),
    Fast (n ∘ p) env (e ∘ p) → FastV (n ∘ p) env x →
    FastZ (n ∘ p) env (fun j => q (p j) (x j))

def ShiftOK (n s : I → ℕ) (e : I → Val) (S : ∀ i, Trip G E (s i) →+ Wrd C (s i)) : Prop :=
  ∀ {Y : Type} (p : Y → I) {env : Y → Val} (x : ∀ j, Trip G E (s (p j))),
    Fast (n ∘ p) env (e ∘ p) → FastV (n ∘ p) env x →
    FastV (n ∘ p) env (fun j => S (p j) (x j))

def LargeOracle (G E C : Type) [Fintype G] [Fintype E] [Fintype C]
    [AddCommGroup G] [AddCommGroup E] [AddCommGroup C] (k T : ℕ) : Prop :=
  ∀ {I : Type} {n s : I → ℕ} {e : I → Val} (D : ∀ i, Jobs G E C (k*s i)),
    Short n s → FastN n e s → JobsOK n e D →
    ∃ d, Can n e (fun i => T ^ s i) d ∧
      Read n (fun i => k*s i) d (fun i u => (D i (τAt u)).count (xAt u) (yAt u))

def Single (B : Board G E f d h t o) (L : Flag h J) (b k r : ℕ) (C : Type)
    [Fintype C] [AddCommGroup C] : Prop :=
  ∀ {I : Type} {n s : I → ℕ} {e : I → Val} (D : ∀ i, Jobs G E C (k*s i))
    (S : ∀ i, Trip G E (k*s i) →+ Wrd C (k*s i)) (a : ∀ i, Wrd (Fin (J+1)) (k*s i)),
    Short n s → FastN n e s → JobsOK n e D → ShiftOK n (fun i => k*s i) e S →
    FastV n e a → (∀ i, degree (a i) ≤ (b+1)*(k*s i)) →
    ∃ d, Can n e (fun i => r ^ s i) d ∧
      Read n (fun i => k*s i) d (fun i => box B (D i) (S i) L (a i))

def Many (B : Board G E f d h t o) (L : Flag h J) (b k r : ℕ) (C : Type)
    [Fintype C] [AddCommGroup C] : Prop :=
  ∀ {I : Type} {n s : I → ℕ} {e : I → Val} (D : ∀ i, Jobs G E C (k*s i))
    (S : ∀ i, Trip G E (k*s i) →+ Wrd C (k*s i)),
    Short n s → FastN n e s → JobsOK n e D → ShiftOK n (fun i => k*s i) e S →
    WeightsOK L b n (fun i => k*s i) e →
    ∃ d, Can n e (fun i => ((J+1)^k*r) ^ s i) d ∧
      Read n (fun i => k*s i) d (fun i => full B (D i) (S i) L b)

end Boost.Shell
