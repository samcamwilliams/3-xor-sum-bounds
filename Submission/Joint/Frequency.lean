/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.Heavy

noncomputable section
open scoped Classical
namespace Boost.Joint

def FreqGoal : Prop := ∀ {p : ℕ} [Fact p.Prime] {I : Type} {n j t : I → ℕ} {e : I → Val}
    {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] {f : Bag X} {g : Bag Y}
    (u : ∀ i, X i → Vec p (j i)) (v : ∀ i, Y i → Vec p (j i)),
    Short n j → FastN n e j → (∀ i, (2*p)^j i ≤ t i) → Listed n e t X f → Listed n e t Y g →
    FastV (n ∘ Sigma.fst) (withRow e f) (fun z => u z.1 z.2) →
    FastV (n ∘ Sigma.fst) (withRow e g) (fun z => v z.1 z.2) →
    Can n e t (fun i => Offset.tabZ (fun z : Vec p (j i) => ∑ x, ∑ y, if u i x + v i y = z then (1:ℤ) else 0))

def FoldFreqGoal : Prop := ∀ {p k : ℕ} [Fact p.Prime] {I : Type} {n d s j : I → ℕ} {e : I → Val}
    (A B : ∀ i, Finset (Vec p (d i))) (G : ∀ i, Rows p (j i) (d i)),
    Short n d → FastN n e d → Short n s → FastN n e s → (∀ i, Valid p k (s i)) →
    VList n e (fun i => lightTime p (s i)) A → VList n e (fun i => lightTime p (s i)) B →
    MatrixOK n d e j G → (∀ i, j i ≤ room k*s i) →
    Can n e (fun i => lightTime p (s i)) (fun i => Offset.tabZ (fun x => (freq (G i) (A i) (B i) x : ℤ)))

end Boost.Joint
