/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Trade.Linear

noncomputable section
open scoped Classical
open Finset
namespace Boost.Trade
open Boost.Joint
variable [Tariff]

def powerM : ℕ := 10^36

variable {p k j d : ℕ} [Fact p.Prime] (S : Scale p k)

abbrev Box (j d : ℕ) := (Fin j → Fin S.C.maps) × Vec p d × (Fin j → S.D.W)

def countCell (a : Fin S.C.maps) (z : S.D.W) (v : ZMod p) :=
  ((pairs S.D z).filter fun xy => S.C.left a xy.1 = v).card

def weightCell (G : Rows p j d) (q : Box S j d) (x : Vec p d) :=
  ∏ i, countCell S (q.1 i) (q.2.2 i) (push G x i)

def cell (A B : Finset (Vec p d)) (G : Rows p j d) (q : Box S j d) :=
  ∑ x ∈ A, if q.2.1 - x ∈ B then weightCell S G q x else 0

def cells (T : Finset (Vec p d)) (G : Rows p j d) : Finset (Box S j d) :=
  univ.filter fun q => q.2.1 ∈ T ∧ ∀ i, q.2.2 i ∈ S.C.allowed (q.1 i) ∧
    S.C.target (q.1 i) (q.2.2 i) = push G q.2.1 i

def fuel (A B T : Finset (Vec p d)) (G : Rows p j d) :=
  ∑ q ∈ cells S T G, cell S A B G q ^ powerM

def floorFuel (d J j F : ℕ) := 4 * 2^powerM * (S.C.maps*S.mass) *
  (F * S.branches^powerM + J * (S.C.maps*S.mass)^j * (p^(powerM+1)*S.repeats^d)^powerM)

def degree (A B : Finset (Vec p d)) (x : Vec p d) := (A.filter fun a => x-a ∈ B).card

def ContractionGoal : Prop := ∀ {p k j d : ℕ} [Fact p.Prime] (S : Scale p k), 5 ≤ p →
    ∀ (A B T : Finset (Vec p d)) (M : Menu p powerM d) (G : Rows p j d), j < d → Free G →
    ∃ a, Free (step G (M.row a)) ∧
      p^powerM * fuel S A B T (step G (M.row a)) ≤ floorFuel S d T.card j (fuel S A B T G)

def ShrinkGoal : Prop := ∀ {p k s : ℕ} [Fact p.Prime] (S : Scale p k), 2^powerM ≤ p →
    baseK ≤ k → k ≤ lastK → powerM ≤ s → ∀ J, J ≤ p^(spanN*s) → ∀ F : ℕ → ℕ,
    F 0 ≤ J * (p^((k+2*gap)*s))^powerM →
    (∀ j < room k*s, p^powerM * F (j+1) ≤ floorFuel S (room k*s) J j (F j)) →
    F (room k*s) ≤ (p^(gap*s))^powerM

end Boost.Trade
