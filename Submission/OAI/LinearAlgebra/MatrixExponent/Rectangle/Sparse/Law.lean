/- Modified from openai/math for Lean 4.33.1 and the discrete matrix-rank bound. -/
import Submission.OAI.LinearAlgebra.MatrixExponent.Rectangle.Weights
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

section
/-! # Decompositions of weighted rectangular products -/

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F : Type*} [Field F] {i j k i' j' k' I J K r s : ℕ}

/-- One term for every row, column and inner index. -/
theorem weighted_volume (w : Fin i → Fin j → Fin k → F) : WeightedRankLE w (i * j * k) := by
  rw [mul_right_comm i j k]
  let e : Fin (i * k * j) ≃ Pos i k × Fin j :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))
  refine ⟨fun l x => if (e l).1 = x then 1 else 0,
    fun l y => if (e l).1.2 = y.1 ∧ (e l).2 = y.2 then 1 else 0,
    fun l z => if (e l).1.1 = z.1 ∧ (e l).2 = z.2 then w (e l).1.1 (e l).2 (e l).1.2 else 0, ?_⟩
  intro x y z
  rw [Fintype.sum_eq_single (e.symm (x, y.2))]
  · by_cases h : x.2 = y.1 <;> simp [h]
  · intro l hl
    by_cases h : (e l).1 = x
    · have h' : (e l).2 ≠ y.2 := fun h' => hl (e.eq_symm_apply.mpr (Prod.ext h h'))
      simp [h']
    · simp [h]

/-- Tensor two decompositions, allowing an arbitrary enumeration of paired
side indices. Summing over the paired terms factors the coefficient identity. -/
theorem WeightedRankLE.tensor {w : Fin i → Fin j → Fin k → F} {v : Fin i' → Fin j' → Fin k' → F}
    (h : WeightedRankLE w r) (h' : WeightedRankLE v s)
    (u : Fin I ≃ Pos i i') (q : Fin J ≃ Pos j j') (p : Fin K ≃ Pos k k') :
    WeightedRankLE (fun x y z => w (u x).1 (q y).1 (p z).1 * v (u x).2 (q y).2 (p z).2) (r * s) := by
  obtain ⟨a, b, c, h⟩ := h
  obtain ⟨a', b', c', h'⟩ := h'
  let coeff {n m g l N M : ℕ} (e : Fin N ≃ Pos n m) (f : Fin M ≃ Pos g l)
      (α : Fin r → Pos n g → F) (β : Fin s → Pos m l → F) (t : Fin (r * s)) (x : Pos N M) :=
    α (finProdFinEquiv.symm t).1 ((e x.1).1, (f x.2).1) *
      β (finProdFinEquiv.symm t).2 ((e x.1).2, (f x.2).2)
  refine ⟨coeff u p a a', coeff p q b b', coeff u q c c', ?_⟩
  intro x y z
  calc
    _ = (∑ l, a l ((u x.1).1, (p x.2).1) * b l ((p y.1).1, (q y.2).1) *
          c l ((u z.1).1, (q z.2).1)) *
        (∑ l, a' l ((u x.1).2, (p x.2).2) * b' l ((p y.1).2, (q y.2).2) *
          c' l ((u z.1).2, (q z.2).2)) := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l' _
      simp only [coeff, Equiv.symm_apply_apply]
      rw [mul_mul_mul_comm (a _ _), mul_mul_mul_comm]
    _ = _ := by
      rw [h, h', ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
      have he {n m N : ℕ} (e : Fin N ≃ Pos n m) (u v : Fin N) :
          u = v ↔ (e u).1 = (e v).1 ∧ (e u).2 = (e v).2 :=
        e.injective.eq_iff.symm.trans Prod.ext_iff
      simp only [he u x.1 z.1, he p x.2 y.1, he q y.2 z.2, and_assoc, and_left_comm, and_comm]

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section
/-! Permutation symmetry and the elementary area and volume bounds. -/

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F : Type*} [Field F] {i j k r : ℕ}

theorem RankLE.cycle (h : RankLE F i j k r) : RankLE F j k i r := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨fun l x => c l x.swap, a, fun l z => b l z.swap, ?_⟩
  intro x y z
  simpa only [Prod.fst_swap, Prod.snd_swap, mul_assoc, mul_comm, mul_left_comm,
    and_assoc, and_comm, and_left_comm, eq_comm] using h y z.swap x.swap

theorem RankLE.transpose (h : RankLE F i j k r) : RankLE F j i k r := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨fun l x => b l x.swap, fun l y => a l y.swap, fun l z => c l z.swap, ?_⟩
  intro x y z
  simpa only [Prod.fst_swap, Prod.snd_swap, mul_comm, and_assoc, and_comm, and_left_comm,
    eq_comm] using h y.swap x.swap z.swap

/-- Fixing the inner index gives an identity submatrix of the output flattening. -/
theorem RankLE.area (h : RankLE F i j k r) (hk : 0 < k) : i * j ≤ r := by
  obtain ⟨a, b, c, h⟩ := h
  let v : Fin k := ⟨0, hk⟩
  let A : Matrix (Pos i j) (Fin r) F := fun x l => a l (x.1, v) * b l (v, x.2)
  let B : Matrix (Fin r) (Pos i j) F := c
  have hAB : A * B = 1 := by
    ext x z
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [A, B, Prod.ext_iff, true_and] using h (x.1, v) (v, x.2) z
  have := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  simpa only [hAB, Matrix.rank_one, Pos, Fintype.card_prod, Fintype.card_fin] using this

/-- One product per row, column and inner index. -/
theorem rank_volume (F : Type*) [Field F] (i j k : ℕ) : RankLE F i j k (i * j * k) :=
  weighted_volume (fun (_ : Fin i) (_ : Fin j) (_ : Fin k) => (1 : F))

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section
/-! Tensor products, powers and cyclic symmetrization of rectangular decompositions. -/

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F K : Type*} [Field F] [Field K] {i j k i' j' k' r s : ℕ}

theorem RankLE.map (h : RankLE F i j k r) (f : F →+* K) : RankLE K i j k r := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨fun l x => f (a l x), fun l y => f (b l y), fun l z => f (c l z), ?_⟩
  intro x y z
  simpa only [map_sum, map_mul, apply_ite f, map_one, map_zero] using congrArg f (h x y z)

/-- Split each matrix index into two digits and multiply the corresponding
coefficients. Summing over pairs of terms factors the coefficient identity. -/
theorem RankLE.tensor (h : RankLE F i j k r) (h' : RankLE F i' j' k' s) :
    RankLE F (i * i') (j * j') (k * k') (r * s) := by
  have hw : WeightedRankLE (fun (_ : Fin i) (_ : Fin j) (_ : Fin k) => (1 : F)) r := h
  have hv : WeightedRankLE (fun (_ : Fin i') (_ : Fin j') (_ : Fin k') => (1 : F)) s := h'
  have ht := hw.tensor hv finProdFinEquiv.symm finProdFinEquiv.symm finProdFinEquiv.symm
  simp only [one_mul] at ht
  exact ht

theorem RankLE.pow (h : RankLE F i j k r) (p : ℕ) :
    RankLE F (i ^ p) (j ^ p) (k ^ p) (r ^ p) := by
  induction p with
  | zero => simpa using rank_volume F 1 1 1
  | succ p ih => simpa only [pow_succ] using ih.tensor h

/-- Tensoring the three cyclic arrangements makes all sides equal to the volume. -/
theorem RankLE.symmetrize (h : RankLE F i j k r) : MatrixExponent.RankLE F (i * j * k) (r ^ 3) := by
  change RankLE F (i * j * k) (i * j * k) (i * j * k) (r ^ 3)
  simpa only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc, mul_comm, mul_left_comm] using
    (h.tensor h.cycle).tensor h.cycle.cycle

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end
