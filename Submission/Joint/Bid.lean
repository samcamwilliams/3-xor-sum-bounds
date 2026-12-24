/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.Scene

noncomputable section
open scoped Classical
namespace Boost.Joint
open Offset

variable {K H : Type} [Fintype K] [Fintype H] [AddCommGroup K] [AddCommGroup H]
  {L p r c s m : ℕ} [Fact p.Prime]

def Scene.bid (F : Scene K H L p r c m s) (w : Fin L → K × H) (cap d u l : ℕ) : Quote (Vec p c) s :=
  if F.rare cap u then
    ⟨fun v => p^(bill*(l*s)) * F.estimate w d v, F.specialCost cap l⟩
  else ⟨F.exacts w, F.normalCost cap⟩

def offers (w : Fin L → K × H) (cap d u l : ℕ) (P : Plan (K × H) L m s)
    (D : Jobs (K × H) (Vec p r) (Vec p c) s) (a b : Wrd (K × H) s) (i j : Fin m) :=
  (Scene.mk P D a b i j).bid w cap d u l

def BidGoal : Prop := ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime] {r c d u l : ℕ},
    ∀ {L : ℕ} {K H : Type}
    [Fintype K] [Fintype H] [AddCommGroup K] [AddCommGroup H]
    (_ : Dimensions p r c d u l K H L) (w : Fin L → K × H) (cap : ℕ) {I : Type} {n m s : I → ℕ} {e : I → Val}
    (F : ∀ i, Scene K H L p r c (m i) (s i)), SceneOK n e F →
    let Q := fun i => (F i).bid w cap d u l
    QuoteOK n e Q ∧ ∀ (v : ∀ i, Blocks p c (s i)), FastV n e v →
      TList n e (fun i => (Q i).work + (Q i).hist (v i)) w F v

def CorrectionGoal : Prop := ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime] {r c d u l : ℕ},
    ∀ {L : ℕ} {K H : Type}
    [Fintype K] [Fintype H] [AddCommGroup K] [AddCommGroup H]
    (_ : Dimensions p r c d u l K H L) (w : Fin L → K × H) (cap : ℕ) {I : Type} {n m s : I → ℕ} {e : I → Val}
    (P : ∀ i, Plan (K × H) L (m i) (s i)) (D : ∀ i, Jobs (K × H) (Vec p r) (Vec p c) (s i))
    (a b : ∀ i, Wrd (K × H) (s i)) (δ : ∀ i, Fin (m i) → Blocks p c (s i)),
    Short n s → FastN n e s → Poly n m → FastN n e m → PlanOK n e P → JobsOK n e D →
    FastV n e a → FastV n e b → (∀ i, Sized (P i)) → ListOK n e (fun i j => vec (δ i j)) →
    let Q := fun i => offers w cap d u l (P i) (D i) (a i) (b i)
    ∃ out, Can n e (fun i => m i ^ 2 + bidWork (Q i) + bidHits (Q i) (δ i)) out ∧
      ResultOK n out (fun i t => correction w (P i) (D i t) (a i) (b i) (δ i))

end Boost.Joint
