/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.Bid
import Submission.Joint.ListMore

noncomputable section
open scoped Classical
namespace Boost.Joint.Correct
open Offset Finset

variable {K H : Type} [Fintype K] [Fintype H] [AddCommGroup K] [AddCommGroup H]
    {L p r c s m : ℕ} [Fact p.Prime]

abbrev Off (m : ℕ) := {q : Fin m × Fin m // q.1 ≠ q.2}

theorem sub_sum {A B : Type} [Fintype A] [AddCommMonoid B] (pred : A → Prop)
    [DecidablePred pred] (f : A → B) :
    (∑ x : {x // pred x}, f x.val) = ∑ x, if pred x then f x else 0 := by
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) _).symm

theorem off_sum {B : Type} [AddCommMonoid B] (f : Fin m → Fin m → B) :
    (∑ q : Off m, f q.val.1 q.val.2) = ∑ i, ∑ j, if i = j then 0 else f i j := by
  rw [sub_sum (fun q : Fin m × Fin m => q.1 ≠ q.2) (fun q => f q.1 q.2), Fintype.sum_prod_type]
  simp only [ne_eq,ite_not]

theorem cost (Q : Fin m → Fin m → Quote (Vec p c) s) (δ : Fin m → Blocks p c s) :
    m ^ 2 + (∑ q : Off m, ((Q q.val.1 q.val.2).work +
      (Q q.val.1 q.val.2).hist (δ q.val.1 - δ q.val.2))) = m ^ 2 + bidWork Q + bidHits Q δ := by
  rw [sum_add_distrib,off_sum (fun i j => (Q i j).work),
    off_sum (fun i j => (Q i j).hist (δ i - δ j)),← add_assoc]
  rfl

def addr (i : Fin m) (t : Blocks p r s) (z : Wrd (K × Cube L) s) :=
  Join.code i.val (Join.code (Radix.code z) (Radix.code t))

omit [Fintype H] [AddCommGroup K] [AddCommGroup H] in
theorem addr_eq (i k : Fin m) (t t' : Blocks p r s) (z z' : Wrd (K × Cube L) s) :
    addr i t z = addr k t' z' ↔ i = k ∧ z = z' ∧ t = t' := by
  simp only [addr,Join.code_eq,Radix.code_injective.eq_iff,Fin.val_inj]

variable (w : Fin L → K × H) (P : Plan (K × H) L m s)
    (D : Jobs (K × H) (Vec p r) (Vec p c) s) (a b : Wrd (K × H) s)
    (δ : Fin m → Blocks p c s)

abbrev RowsAt := Σ q : Off m,
  (Scene.mk P D a b q.val.1 q.val.2).selected w (δ q.val.1 - δ q.val.2)

def score (j : Fin m) (y : Token K L p r s) : ℤ :=
  (D y.2.2).wf (leftAt w a y.1) y.2.1 * (D y.2.2).wg (rightAt w P b j y.1) y.2.1

def key (x : RowsAt w P D a b δ) := addr x.1.val.1 x.2.val.2.2 x.2.val.1

def weight (x : RowsAt w P D a b δ) := score w P D a b x.1.val.2 x.2.val

omit [Fintype K] [Fintype H] in
theorem tint_hit (i j : Fin m) (y : Token K L p r s) :
    (Scene.mk P D a b i j).tint w y.1 y.2.1 y.2.2 = δ i - δ j ↔
    Offset.hit w P (D y.2.2) a b δ i j y.1 y.2.1 := by
  simp only [Scene.tint, Offset.hit, sub_eq_sub_iff_add_eq_add, add_comm (δ i)]

omit [Fintype H] in
theorem row_sum (i j k : Fin m) (t : Blocks p r s) (z : Wrd (K × Cube L) s) :
    (∑ x : (Scene.mk P D a b i j).selected w (δ i - δ j),
      if addr i x.val.2.2 x.val.1 = addr k t z then score w P D a b j x.val else 0) =
      if i = k then ∑ u, entry w P (D t) a b δ i j z u else 0 := by
  rw [sub_sum _ (fun y : Token K L p r s =>
    if addr i y.2.2 y.1 = addr k t z then score w P D a b j y else 0)]
  trans ∑ y : Token K L p r s, if addr i y.2.2 y.1 = addr k t z then
    entry w P (D y.2.2) a b δ i j y.1 y.2.1 else 0
  · apply sum_congr rfl
    intro y _
    simp only [tint_hit,entry,score]
    split_ifs <;> rfl
  · simp only [Fintype.sum_prod_type, addr_eq, ite_and, sum_ite_irrel, sum_const_zero,
      Fintype.sum_ite_eq']

set_option synthInstance.maxSize 512 in
omit [Fintype H] in
theorem total (k : Fin m) (t : Blocks p r s) (z : Wrd (K × Cube L) s) :
    (∑ x : RowsAt w P D a b δ, if key w P D a b δ x = addr k t z then weight w P D a b δ x else 0) =
      correction w P (D t) a b δ k z := by
  rw [Fintype.sum_sigma]
  trans ∑ q : Off m, if q.val.1 = k then
    ∑ u, entry w P (D t) a b δ q.val.1 q.val.2 z u else 0
  · exact sum_congr rfl fun q _ => row_sum w P D a b δ q.val.1 q.val.2 k t z
  rw [off_sum (fun i j => if i = k then ∑ u, entry w P (D t) a b δ i j z u else 0),
    sum_eq_single k]
  · simp [correction]
  · intro i _ h
    simp [h]
  · simp

end Boost.Joint.Correct
