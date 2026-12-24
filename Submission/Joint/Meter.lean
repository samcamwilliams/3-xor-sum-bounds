/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.Engine
import Submission.Boost.Conv

noncomputable section
open scoped Classical
open Finset Real
namespace Boost.Joint

variable {D : Domain} (K : Engine D)

structure Price (cut cap bank extra : ℕ) : Prop where
  maxCost : ∀ x, K.cost x ≤ cap
  bank_pos : 0 < bank
  extra_pos : 0 < extra
  shared : ∃ a : ℝ, 0 ≤ a ∧
    (∑ x : D.W, exp (a * ((cut : ℝ) - K.cost x))) ≤ bank
  private_cost : (∀ z ∈ D.tgt, K.cost z ≤ cut) ∨
    ∃ a : ℝ, 0 ≤ a ∧ ∀ z ∈ D.tgt,
      (∑ x : D.W, if K.rel x z then exp (a * ((K.cost x : ℝ) - cut)) else 0) ≤ extra

def engineTime (cap bank extra s J : ℕ) := ((cap+1)*bank)^s + J * ((cap+1)*extra)^s

def Runs (cap bank extra : ℕ) : Prop :=
  ∀ {I : Type} {n s J : I → ℕ} {e : I → Val}
    (f g : ∀ i, (Fin (s i) → D.W) → ℤ) (z : ∀ i, Fin (J i) → Fin (s i) → D.W),
    Short n s → FastN n e s → Poly n J → FastN n e J →
    (∀ i x, f i x ≠ 0 → ∀ j, x j ∈ D.src) → (∀ i x, g i x ≠ 0 → ∀ j, x j ∈ D.src) →
    (∀ i q j, z i q j ∈ D.tgt) →
    (FastZ (n ∘ Sigma.fst) (fun j : Σ i, Fin (s i) → D.W => .pair (e j.1) (vec j.2))
      (fun j => f j.1 j.2)) →
    (FastZ (n ∘ Sigma.fst) (fun j : Σ i, Fin (s i) → D.W => .pair (e j.1) (vec j.2))
      (fun j => g j.1 j.2)) →
    (Fast (n ∘ Sigma.fst) (ext e J) (fun j => vec (z j.1 j.2))) →
    Can n e (fun i => engineTime cap bank extra (s i) (J i))
      (fun i => .tab (fun q : Fin (J i) => .num
        ((K.scale : ℤ)^s i * D.conv (f i) (g i) (z i q))))

def MeterGoal : Prop := ∀ {D : Domain} (K : Engine D) (cut cap bank extra : ℕ),
  Price K cut cap bank extra → Runs K cap bank extra

end Boost.Joint
