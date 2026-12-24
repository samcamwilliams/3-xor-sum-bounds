/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.PassKeys

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell
open Joint Offset Tensor Strip

namespace PassBuild

variable {p : ℕ} [Fact p.Prime] {I : Type} {n a c t : I → ℕ} {e : I → Val}
  {X Y Z : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Z i)]
  {fy : Bag Y} {fz : Bag Z}

theorem finish (D : ∀ i, Pass (X i) (Y i) (Z i) p (a i) (c i)) (M : ∀ i, Rows p (c i) (a i))
    (hy : Keyed n e t fy (fun i => lhs (D i) (M i)))
    (hz : Keyed n e t fz (fun i => rhs (D i) (M i)))
    (ht : ∀ i, card (matchesAt (D i) (M i)) ≤ t i) :
    Listed n e t (fun i => allHits (D i) (M i))
      (fun i x => .pair (fy i ((D i).left x.val)) (fz i ((D i).right x.val))) := by
  have join := hy.rows.join hz.rows (fun i => lhs (D i) (M i)) (fun i => rhs (D i) (M i))
    hy.fast hy.poly hz.fast hz.poly
  have small := join.mono (Within.add (f := t+t) (g := fun i => card (matchesAt (D i) (M i)))
    (.add (.of_le (fun _ => le_rfl)) (.of_le (fun _ => le_rfl))) (.of_le ht))
  apply small.map (fun i => (full (D i) (M i)).symm)
  apply (Can.snd ..).congr
  intro q
  exact congrArg (fun z : Y q.1 × Z q.1 => Val.pair (fy q.1 z.1) (fz q.1 z.2))
    (full_val (D q.1) (M q.1) q.2).symm

end PassBuild

open PassBuild

set_option maxHeartbeats 1000000 in
theorem strict {p : ℕ} [Fact p.Prime] {I : Type} {n t a c : I → ℕ} {e : I → Val}
    {X Y Z : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Z i)]
    {fy : Bag Y} {fz : Bag Z} (D : ∀ i, Pass (X i) (Y i) (Z i) p (a i) (c i))
    (nz : ∀ i x, src (D i) x ≠ 0) :
    Short n a → FastN n e a → Short n c → FastN n e c → (∀ i, 0 < t i) →
    (∀ i, 2^(c i) * card (X i) ≤ p^(c i) * t i) →
    Listed n e t Y fy → Listed n e t Z fz →
    FastN (n ∘ Sigma.fst) (withRow e fy) (fun z => (D z.1).kl z.2) →
    Poly (n ∘ Sigma.fst) (fun z : Σ i, Y i => (D z.1).kl z.2) →
    FastN (n ∘ Sigma.fst) (withRow e fz) (fun z => (D z.1).kr z.2) →
    Poly (n ∘ Sigma.fst) (fun z : Σ i, Z i => (D z.1).kr z.2) →
    FastV (n ∘ Sigma.fst) (withRow e fy) (fun z => (D z.1).vl z.2) →
    FastV (n ∘ Sigma.fst) (withRow e fz) (fun z => (D z.1).vr z.2) →
    FastV (n ∘ Sigma.fst) (withRow e fy) (fun z => (D z.1).dl z.2) →
    FastV (n ∘ Sigma.fst) (withRow e fz) (fun z => (D z.1).dr z.2) →
    ∃ M : ∀ i, Rows p (c i) (a i), Can n e t (fun i => matrix (M i)) ∧
      Listed n (fun i => .pair (e i) (matrix (M i))) t (fun i => allHits (D i) (M i))
        (fun i x => .pair (fy i ((D i).left x.val)) (fz i ((D i).right x.val))) := by
  intro sa fa sc fc ht bound hy hz fkl pkl fkr pkr fvl fvr fdl fdr
  have prep := prepare D sa fa sc hy hz fkl pkl fkr pkr fvl fvr fdl fdr
  let w := fun i (_ : X i) => (1 : ℕ)
  have pw : Poly n (fun i => ∑ x, w i x) := by
    apply (hy.poly.mul hz.poly).mono
    intro i
    simpa [w, sizeOfBag] using size (D i)
  have score : ∀ {J : Type} (u : J → I) {env : J → Val} {j : J → ℕ} (R : ∀ z, Rows p (j z) (a (u z))),
      Fast (n ∘ u) env (e ∘ u) → MatrixOK (n ∘ u) (a ∘ u) env j R → (∀ z, j z ≤ c (u z)) →
      Can (n ∘ u) env (t ∘ u) (fun z => .nat (assess (w (u z)) (src (D (u z))) (dst (D (u z))) (R z))) := by
    intro J u env j R he hr le
    obtain ⟨left,right⟩ := prep J u R he hr le
    exact (countPairs left right).congr fun z => congrArg Val.nat (card_matches (D (u z)) (R z))
  obtain ⟨M, build, spec⟩ := shear w (fun i => src (D i)) (fun i => dst (D i))
    nz sa fa sc fc ht pw score
  let env := fun i => Val.pair (e i) (matrix (M i))
  have he : Fast n env e := Can.fst ..
  have hm : MatrixOK n a env c M := ⟨sc, Fast.comp he fc, Can.snd ..⟩
  obtain ⟨left,right⟩ := prep I id M he hm (fun _ => le_rfl)
  refine ⟨M,build,finish D M left right ?_⟩
  intro i
  rw [card_matches]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Fact.out : p.Prime).pos (c i))
  exact (spec i).trans (by simpa [w] using bound i)

set_option maxHeartbeats 1000000 in
theorem pass_goal : PassGoal := by
  intro p inst I n t a c e X Y Z _ _ _ fy fz D sa fa sc fc ht bound hy hz fkl pkl fkr pkr fvl fvr fdl fdr
  obtain ⟨left,vl,dl⟩ := splitRows (fun _ : Unit => (0 : ZMod p)) sa fa
    (fun i => (D i).kl) (fun i => (D i).vl) (fun i => (D i).dl) hy fkl pkl fvl fdl
  obtain ⟨right,vr,dr⟩ := splitRows (fun x : Gap p => x.val) sa fa
    (fun i => (D i).kr) (fun i => (D i).vr) (fun i => (D i).dr) hz fkr pkr fvr fdr
  have small (i : I) : 2^(c i) * card (Active (D i)) ≤ p^(c i) * t i := by
    apply le_trans _ (bound i)
    exact Nat.mul_le_mul_left _ (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
  obtain ⟨M,build,hits⟩ := strict (fun i => splitPass (D i))
    (fun _ x => sub_ne_zero.mpr x.property) sa fa sc fc ht small left.rows right.rows
    left.fast left.poly right.fast right.poly vl vr dl dr
  refine ⟨M,build,?_⟩
  apply hits.map (fun i => uncut (D i) (M i))
  exact Fast.pair (Fast.fst (Fast.fst (Can.snd ..))) (Fast.fst (Fast.snd (Can.snd ..)))

#print axioms pass_goal

end Boost.Shell
