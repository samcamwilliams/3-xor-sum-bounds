/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Multinomial

noncomputable section
open Finset Real
namespace Boost.Joint

def slip : ℝ := 1 / 10^16

structure Profile where
  b : ℕ
  two : 2 ≤ b
  c : Fin b → ℕ
  pos : ∀ i, 0 < c i
  cut : Bool → ℕ
  tilt : ℝ
  back : ℝ
  tilt_pos : 0 < tilt
  back_pos : 0 < back

namespace Profile

variable (P : Profile)

def cnt (i : Fin P.b) := (i.val+1) * P.c i
def len := ∑ i, P.cnt i
def weight := ∑ i, P.cnt i * i.val
def hist := ∑ i, (P.cnt i : ℝ) * (log P.len - log (P.cnt i))
def splits := ∑ i, (P.cnt i : ℝ) * log (i.val+1 : ℕ)
def rate := (P.hist + P.splits) / 2
def bank (t : ℕ) := (P.len : ℝ) * log (∑ i : Fin P.b, exp (-P.tilt * i.val)) + P.tilt * t
def first : Fin P.b := ⟨0, by have := P.two; omega⟩
def used := P.len - P.cnt P.first
def near (q : Bool) := (P.used : ℝ) * log (1 / (1 - exp (-P.back))) + P.back * ((P.weight : ℝ) - P.cut q)

def gain (q : Bool) : ℝ := if q then 3100000000000 * slip else 3430000000030 * slip
def tail (q : Bool) : ℝ := if q then 35700 / 1000000 else 37450 / 1000000

structure Good (u : ℝ) : Prop where
  cut_le : ∀ q, P.cut q ≤ P.weight
  rate_pos : 0 < P.rate
  entropy : (1 + 7 * slip) * P.rate < u * P.hist
  top : u * P.hist < (1 + 10 * slip) * P.rate
  full : u * P.bank P.weight < (1 + 1 / 10^7) * P.rate
  cheap : ∀ q, u * P.bank (P.cut q) < (1 - gain q) * P.rate
  extra : ∀ q, u * P.near q < tail q * P.rate

end Profile

def Profiles : Prop := ∀ u : ℝ, 5005 / 10000 ≤ u → u ≤ 830000 / 1000000 → ∃ P : Profile, P.Good u

end Boost.Joint
