/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.Spec
import Submission.Boost.Block

noncomputable section
open scoped Classical
open Finset Real Filter
namespace Boost.Joint

namespace Profile

variable (P : Profile) (l : ℕ)

abbrev Word := Fin (P.len * l) → Fin P.b

def degree (x : P.Word l) := ∑ j, (x j).val

def space : Domain where
  W := P.Word l
  src := univ.filter fun x => 2 * P.degree l x = P.weight * l
  tgt := univ.filter fun z => (∀ i, (univ.filter fun j => z j = i).card = P.cnt i * l) ∧
    P.degree l z = P.weight * l
  add x y z := ∀ j, (x j).val + (y j).val = (z j).val

end Profile

structure Labels (p : ℕ) (D : Domain) where
  maps : ℕ
  left : Fin maps → D.W → ZMod p
  right : Fin maps → D.W → ZMod p
  target : Fin maps → D.W → ZMod p
  allowed : Fin maps → Finset D.W
  sub : ∀ i, allowed i ⊆ D.tgt
  hom : ∀ i x y z, D.add x y z → left i x + right i y = target i z
  full : ∀ a b, ∃ i, ∃ x ∈ D.src, ∃ y ∈ D.src, ∃ z ∈ allowed i,
    D.add x y z ∧ left i x = a ∧ right i y = b

def pairs (D : Domain) (z : D.W) := (D.src ×ˢ D.src).filter fun xy => D.add xy.1 xy.2 z

structure Thin {p : ℕ} {D : Domain} (C : Labels p D) (u : ℝ) : Prop where
  few : log C.maps ≤ slip / 1000 * log p
  fibers : ∀ i v, u * log ((C.allowed i).filter (fun z => C.target i z = v)).card ≤
    (1 - u + 12 * slip) * log p
  total : ∀ i, u * log (C.allowed i).card ≤ (1 + 12 * slip) * log p
  splits : ∀ z ∈ D.tgt, u * log (pairs D z).card ≤ (2*u - 1 - 6*slip) * log p
  mult : ∀ i z v, z ∈ C.allowed i →
    log ((pairs D z).filter fun xy => C.left i xy.1 = v).card ≤ slip / 1000 * log p

def ChartGoal : Prop := ∀ (P : Profile) (u : ℝ), 5005 / 10000 ≤ u → u ≤ 97 / 100 →
  P.Good u → ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∃ l : ℕ,
    log p ≤ l * P.rate ∧ l * P.rate ≤ (1 + slip / 10000) * log p ∧
    ∃ C : Labels p (P.space l), Thin C u

end Boost.Joint
