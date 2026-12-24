/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Matrix
open scoped RealInnerProductSpace Matrix

namespace Boost.Chord.Lift

def rows (a b c : E) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (![a,b,c] i) j

theorem row_inner (a b c x : E) (i : Fin 3) :
    (rows a b c *ᵥ x.ofLp) i = ⟪![a,b,c] i,x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp [rows, mulVec, dotProduct]

theorem gram_rows (a b c : E) : gram a b c = rows a b c * (rows a b c)ᵀ := by
  ext i j
  exact (row_inner a b c (![a,b,c] j) i).symm

def jac (a b c : E) (h : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Fin.snoc (α := fun _ => Fin 4 → ℝ)
    (fun i => Fin.cons (α := fun _ => ℝ) (-h i) (fun j => h i * rows a b c i j))
    (Fin.cons (α := fun _ => ℝ) (∑ i, h i) (fun _ => 0)))

def coord (u : ℝ) (x : E) : V4 := Fin.cons (α := fun _ => ℝ) u x.ofLp

theorem jac_apply (a b c : E) (h : Fin 3 → ℝ) (u : ℝ) (x : E) (i : Fin 3) :
    (jac a b c h *ᵥ coord u x) i.castSucc = h i * (⟪![a,b,c] i,x⟫ - u) := by
  rw [← row_inner]
  simp only [mulVec, dotProduct, jac, of_apply, Fin.snoc_castSucc, coord]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc, ← Finset.mul_sum]
  ring

theorem jac_last (a b c : E) (h : Fin 3 → ℝ) (u : ℝ) (x : E) :
    (jac a b c h *ᵥ coord u x) (Fin.last 3) = (∑ i, h i) * u := by
  simp only [mulVec, dotProduct, jac, of_apply, Fin.snoc_last, coord]
  rw [Fin.sum_univ_succ]
  simp

theorem jac_det (a b c : E) (h : Fin 3 → ℝ) :
    (jac a b c h).det = -(∑ i, h i) * ((∏ i, h i) * (rows a b c).det) := by
  rw [det_succ_row _ (Fin.last 3), Fin.sum_univ_succ]
  have hsub : (jac a b c h).submatrix (Fin.last 3).succAbove (0 : Fin 4).succAbove =
      Matrix.of fun i j => h i * rows a b c i j := by
    ext i j
    simp only [submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero, jac, of_apply,
      Fin.snoc_castSucc, Fin.cons_succ]
  rw [hsub, det_mul_column]
  simp only [jac, of_apply, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  norm_num

theorem jac_abs (a b c : E) (h : Fin 3 → ℝ) (hh : ∀ i, 0 < h i) :
    |(jac a b c h).det| = Real.sqrt (gram a b c).det * (∏ i, h i) * (∑ i, h i) := by
  have hs := Finset.sum_pos (s := Finset.univ) (fun i _ => hh i) Finset.univ_nonempty
  have hp := Finset.prod_pos (s := Finset.univ) (fun i _ => hh i)
  rw [jac_det, gram_rows, det_mul, det_transpose, ← sq, Real.sqrt_sq_eq_abs,
    abs_mul, abs_neg, abs_mul, abs_of_pos hs, abs_of_pos hp]
  ring

theorem cols_apply (a b c : E) (h : Fin 3 → ℝ) (hh : ∀ i, 0 < h i) (u : ℝ) (x : E) :
    cols h *ᵥ (jac a b c h *ᵥ coord u x) = rows a b c *ᵥ x.ofLp := by
  have hs := Finset.sum_pos (s := Finset.univ) (fun i _ => hh i) Finset.univ_nonempty
  funext i
  rw [row_inner, mulVec, dotProduct, Fin.sum_univ_castSucc]
  have hc (j : Fin 4) : cols h i j = (if j = Fin.last 3 then 1 / (∑ l, h l)
    else if j = i.castSucc then 1 / h i else 0) := rfl
  simp only [hc, Fin.castSucc_ne_last, ↓reduceIte, Fin.castSucc_inj, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, jac_apply, jac_last]
  have hi := hh i
  field_simp
  ring

theorem quadratic (A : Matrix (Fin 3) (Fin 3) ℝ) (C : Matrix (Fin 3) (Fin 4) ℝ)
    (ha : A.det ≠ 0) (t : V4) (x : Fin 3 → ℝ) (ht : C *ᵥ t = A *ᵥ x) :
    t ⬝ᵥ (Cᵀ * (A * Aᵀ)⁻¹ * C) *ᵥ t = x ⬝ᵥ x := by
  have hat : IsUnit Aᵀ.det := by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr ha
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ht,
    Matrix.mul_inv_rev, ← mulVec_mulVec, mulVec_mulVec x A⁻¹ A,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha), one_mulVec,
    ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_nonsing_inv _ hat,
    one_mulVec]

theorem exponent_jac (a b c : E) (h : Fin 3 → ℝ) (hh : ∀ i, 0 < h i)
    (hg : 0 < (gram a b c).det) (u : ℝ) (x : E) :
    exponent ((cols h)ᵀ * (gram a b c)⁻¹ * cols h) (jac a b c h *ᵥ coord u x) = kernel x := by
  have ha : (rows a b c).det ≠ 0 := by
    rw [gram_rows, det_mul, det_transpose] at hg
    exact left_ne_zero_of_mul hg.ne'
  have aux (M : Matrix (Fin 4) (Fin 4) ℝ) (t : V4) :
      (∑ i, ∑ j, M i j * t i * t j) = t ⬝ᵥ M *ᵥ t := by
    simp only [mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [exponent, aux, gram_rows, quadratic _ _ ha _ _ (cols_apply a b c h hh u x), kernel,
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp

end Boost.Chord.Lift
