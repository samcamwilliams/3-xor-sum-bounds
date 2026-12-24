/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Phase.Supply

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Phase
open Mid (Bits)

abbrev Law := ℕ → ℕ → ℚ
abbrev Cost := ℕ → ℕ → ℕ
abbrev PairCost := ℕ → ℕ → ℕ → ℕ → ℕ

def units (w : Law) (k j : ℕ) : ℚ := k.choose j * w k j

structure Fair (w : Law) (k : ℕ) : Prop where
  nn : ∀ i, i ≤ k → 0 ≤ w k i
  sum : (∑ i ∈ Finset.range (k+1), units w k i) = 1

def mean (w : Law) (b : Cost) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (k+1), units w k i * b k i

def joint (u v : Law) (b : PairCost) (k l : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (l+1),
    units u k i * units v l j * b k l i j

variable {m f n : ℕ}

def size (X : Fin m → Fin n) (i : Fin n) := card {j // X j = i}

def prob (X : Fin m → Fin n) (u : Law) (x : Bits m) :=
  ∏ i, u (size X i) (counts X x i)

def toll (X : Fin m → Fin n) (b : Cost) (x : Bits m) :=
  ∑ i, b (size X i) (counts X x i)

def sumCost (X : Fin m → Fin n) (Y : Fin f → Fin n) (b : PairCost) (x : Bits m) (y : Bits f) :=
  ∑ i, b (size X i) (size Y i) (counts X x i) (counts Y y i)

def ProductMass : Prop := ∀ {m n : ℕ} (X : Fin m → Fin n) (u : Law),
    (∀ i, Fair u (size X i)) →
    (∀ x, 0 ≤ prob X u x) ∧ (∑ x, prob X u x) = 1 ∧
    ∀ x, (∑ z, if counts X z = counts X x then prob X u z else 0) =
      ∏ i, units u (size X i) (counts X x i)

def Tight : Prop := ∀ {m n : ℕ} (X : Fin m → Fin n) (u : Law) (b : Cost) (R : ℕ),
    (∀ i, Fair u (size X i)) → (∀ i j, j ≤ size X i → b (size X i) j ≤ R) →
    (∑ x, prob X u x * ((toll X b x:ℚ) - ∑ i, mean u b (size X i))^2) ≤ (n:ℚ)*R^2

def TightPair : Prop := ∀ {m f n : ℕ} (X : Fin m → Fin n) (Y : Fin f → Fin n)
    (u v : Law) (b : PairCost) (R : ℕ),
    (∀ i, Fair u (size X i)) → (∀ i, Fair v (size Y i)) →
    (∀ i j k, j ≤ size X i → k ≤ size Y i → b (size X i) (size Y i) j k ≤ R) →
    (∑ x, ∑ y, prob X u x * prob Y v y *
      ((sumCost X Y b x y:ℚ) - ∑ i, joint u v b (size X i) (size Y i))^2) ≤ (n:ℚ)*R^2

end Boost.Phase
