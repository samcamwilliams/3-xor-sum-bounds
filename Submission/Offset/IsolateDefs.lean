/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Solve

noncomputable section
namespace Boost.Offset

def Unique {p n d k : ℕ} (T : Trial n d) (H : Rows p k d) : Prop :=
  Set.InjOn (hash H ∘ T.L) ↑T.Ls ∧ Set.InjOn (hash H ∘ T.R) ↑T.Rs ∧
  Set.InjOn (hash H ∘ T.U) ↑T.Us

def Regular {n d : ℕ} (T : Trial n d) (p g : ℕ) : Prop :=
  T.Bounded g ∧ T.Tags ∧ T.Modes p ∧ T.Sound ∧ (∀ c ∈ T.Us, ∀ i, (T.U c i).natAbs ≤ g) ∧
  (∀ a ∈ T.Ls, ∀ b ∈ T.Ls, T.L a = T.L b → T.l a = T.l b) ∧
  (∀ a ∈ T.Rs, ∀ b ∈ T.Rs, T.R a = T.R b → T.r a = T.r b) ∧
  (∀ a ∈ T.Us, ∀ b ∈ T.Us, T.U a = T.U b → T.u a = T.u b)

def IsolatedOK (p g : ℕ) [Fact p.Prime] (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ {I : Type} {n d k s t : I → ℕ} {e : I → Val} (T : ∀ i, Trial (n i) (d i))
    (H : ∀ i, Rows p (k i) (d i)), Ready n d e T → MatrixOK n d e k H → Short n s →
    FastN n e s → (∀ i, P (n i) (d i) (k i) (s i) (t i)) → (∀ i, Regular (T i) p g) →
    (∀ i, Unique (T i) (H i)) → Can n e t (fun i => (T i).out)

end Boost.Offset
