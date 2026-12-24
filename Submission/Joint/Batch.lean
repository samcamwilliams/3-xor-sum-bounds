/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.Words

noncomputable section
open scoped Classical
namespace Boost.Joint
open Offset

abbrev Jobs (G E C : Type) (s : ℕ) := Wrd E s → Job G E C s

variable {I G E C : Type} [AddCommGroup E] [Fintype G] [Fintype E] [Fintype C]

structure JobsOK (n : I → ℕ) (e : I → Val) {s : I → ℕ} (D : ∀ i, Jobs G E C (s i)) : Prop where
  ok : ∀ {J : Type} (u : J → I) {r : J → Val} (t : ∀ z, Wrd E (s (u z))),
    Fast (n ∘ u) r (e ∘ u) → FastV (n ∘ u) r t → JobOK (n ∘ u) r (fun z => D (u z) (t z))
  left : ∀ i t x a, (D i t).f x a = (D i 0).f x a
  right : ∀ i t y a, (D i t).g y a = (D i 0).g y (a-t)

  wleft : ∀ i t x a, (D i t).wf x a = (D i 0).wf x a
  wright : ∀ i t y a, (D i t).wg y a = (D i 0).wg y (a-t)

def JointOracle (G E C : Type) [AddCommGroup G] [AddCommGroup E] [AddCommGroup C]
    [Fintype G] [Fintype E] [Fintype C] (b : ℕ) : Prop :=
  ∀ {I : Type} {n s : I → ℕ} {e : I → Val} (D : ∀ i, Jobs G E C (s i)),
    Short n s → FastN n e s → JobsOK n e D →
    ∃ d, Can n e (fun i => (Fintype.card E)^s i * b ^ s i) d ∧
      ∀ {J : Type} (u : J → I) {r : J → Val} (t : ∀ z, Wrd E (s (u z))),
      Fast (n ∘ u) r (d ∘ u) → FastV (n ∘ u) r t →
      TableOK (n ∘ u) r (fun z x y => .num ((D (u z) (t z)).count x y))

end Boost.Joint
