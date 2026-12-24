/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Radix

noncomputable section
open scoped Classical
namespace Boost.Offset

def tabZ {s : ℕ} {A : Type} [Fintype A] (f : (Fin s → A) → ℤ) : Val :=
  Val.tab fun j => .num (f (Radix.all s j))

def kron {A B : Type} [Fintype A] {s : ℕ} (W : B → A → ℤ)
    (f : (Fin s → A) → ℤ) (y : Fin s → B) : ℤ :=
  ∑ x, (∏ t, W (y t) (x t)) * f x

def bilin {A B C R : Type} [Fintype A] [Fintype B] [Fintype R] {s : ℕ}
    (a : R → A → ℤ) (b : R → B → ℤ) (c : C → R → ℤ)
    (f : (Fin s → A) → ℤ) (g : (Fin s → B) → ℤ) : (Fin s → C) → ℤ :=
  kron c fun r => kron a f r * kron b g r

def bilinCost (A B C R : Type) [Fintype A] [Fintype B] [Fintype C] [Fintype R]
    (s : ℕ) : ℕ :=
  max (max (Fintype.card A ^ s) (Fintype.card B ^ s))
    (max (Fintype.card C ^ s) (Fintype.card R ^ s))

end Boost.Offset
