/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.Chart

noncomputable section
open scoped Classical
open Finset Real
namespace Boost.Joint

structure Engine (D : Domain) where
  rel : D.W → D.W → Prop
  refl : ∀ x, rel x x
  trans : ∀ x y z, rel x y → rel y z → rel x z
  cost : D.W → ℕ
  mono : ∀ x y, rel x y → cost x ≤ cost y
  fw : D.W → D.W → ℤ
  bw : D.W → D.W → ℤ
  fw_supp : ∀ u x, fw u x ≠ 0 → rel x u
  bw_supp : ∀ z u, bw z u ≠ 0 → rel u z
  scale : ℕ
  pos : 0 < scale
  correct : ∀ x ∈ D.src, ∀ y ∈ D.src, ∀ z ∈ D.tgt,
    (∑ u : D.W, bw z u * (fw u x * fw u y)) =
      if D.add x y z then (scale : ℤ) else 0

structure Fits (P : Profile) (l : ℕ) (K : Engine (P.space l)) : Prop where
  maxCost : ∀ x, K.cost x ≤ P.len * l * P.b
  target : ∀ z ∈ (P.space l).tgt, K.cost z ≤ P.weight * l
  bank : ∀ t : ℕ, (∑ x, exp (P.tilt * ((t * l : ℕ) - (K.cost x : ℝ)))) ≤ exp (P.bank t * l)
  near : ∀ q, ∀ z ∈ (P.space l).tgt,
    (∑ x, if K.rel x z then exp (P.back * ((K.cost x : ℝ) - (P.cut q * l : ℕ))) else 0) ≤
      exp (P.near q * l)

def EngineGoal : Prop := ∀ (P : Profile) (l : ℕ), ∃ K : Engine (P.space l), Fits P l K

end Boost.Joint
