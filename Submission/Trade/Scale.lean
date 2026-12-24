/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.Mixed

noncomputable section
open scoped Classical
open Finset Filter
namespace Boost.Trade
open Joint

class Tariff where
  drop : ℕ
  upper : drop ≤ 100000000

def spanN : ℕ := 10^40
def gap : ℕ := 10^24
def baseK : ℕ := 1699 * 10^36
def lastK : ℕ := 4995 * 10^36
def room (k : ℕ) := spanN - k

variable [Tariff]

def cutback := Tariff.drop * 10^6
def save : ℕ := (90601000 + 33 * Tariff.drop) * 10^30
def Early (d j : ℕ) := (Tariff.drop+10)*d ≤ 1000000000*(d-j)
instance (d j : ℕ) : Decidable (Early d j) := Nat.decLe ..

def mode (d j : ℕ) := (decide (Early d j), Tariff.drop + 10 - 500000000*(d-j)/d)

structure Scale (p k : ℕ) where
  D : Domain
  C : Labels p D
  K : Engine D
  fan : ℕ
  mass : ℕ
  branches : ℕ
  repeats : ℕ
  cap : ℕ
  bank : Bool × ℕ → ℕ
  extra : Bool × ℕ → ℕ
  price : ∀ b, ∃ cut, Price K cut cap (bank b) (extra b)
  fibers : ∀ i v, ((C.allowed i).filter (fun z => C.target i z = v)).card ≤ fan
  total : ∀ i, (C.allowed i).card ≤ mass
  splits : ∀ z ∈ D.tgt, (pairs D z).card ≤ branches
  mult : ∀ i z v, z ∈ C.allowed i →
    ((pairs D z).filter fun xy => C.left i xy.1 = v).card ≤ repeats
  maps_le : C.maps ^ room k ≤ p^(gap / 100)
  mass_le : mass ^ room k ≤ p^(spanN + 12*gap)
  fan_le : fan ^ room k ≤ p^(k + 12*gap)
  branch_le : branches ^ room k ≤ p^(spanN - 2*k - 6*gap)
  repeat_le : repeats ^ room k ≤ p^(gap / 100)
  stage : ∀ s j d J : ℕ, j+d = room k * s →
    J ≤ (if Early (room k*s) j then mass^j else p^((room k-save)*s)*fan^j) →
    let b := mode (room k*s) j
    C.maps ^ j * mixTime p cap (bank b) (extra b) j d J ≤ p^((spanN - (cutback+20)*gap)*s) * 4

def ScaleGoal : Prop :=
  ∀ k, baseK ≤ k → k ≤ lastK → ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Nonempty (Scale p k)

end Boost.Trade
