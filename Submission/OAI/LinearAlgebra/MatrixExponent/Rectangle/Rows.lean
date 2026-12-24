/- Modified from openai/math for Lean 4.33.1 and the discrete matrix-rank bound. -/
import Submission.OAI.LinearAlgebra.TensorSpectrum.GrowthRow
import Mathlib.Analysis.SpecialFunctions.Log.Basic

section
/-!
# Paired secant inequalities for polynomial multiplication

One application of tripling controls both rows at a common comparison
index. Concavity transports the bound back to *different* indices in
the two rows. The reciprocal inequality then controls a weighted sum
of logarithmic increments.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open OAI.LinearAlgebra.TensorSpectrum

/-- The indices are degrees, one less than the polynomial lengths. -/
structure Row (f g : ℕ → ℝ) (m : ℕ) : Prop where
  pos : ∀ n, 0 < f n
  dec : Antitone (rowDifference f)
  trip : ∀ n, 2 * f n + g n ≤ f (3 * n + m + 2)

variable {f g : ℕ → ℝ} {m n : ℕ}

private theorem Row.slope (h : Row f g m) (n : ℕ) :
    (f n + g n) / (2 * (n : ℝ) + m + 2) ≤ rowDifference f n := by
  have h₁ := (row_secant_bounds f h.dec n (2 * n + m + 2)).1
  rw [show n + (2 * n + m + 2) = 3 * n + m + 2 by omega] at h₁
  push_cast at h₁
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [h.trip n]

private theorem Row.increase (h : Row f g m) {L : ℝ} (hL : L ≤ rowDifference f n)
    {j k : ℕ} (hk : j + k ≤ n) : f j + k * L ≤ f (j + k) := by
  refine le_trans ?_ (row_secant_bounds f h.dec j k).2
  gcongr
  exact hL.trans (h.dec hk)

private theorem log_increase {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y - x) / y ≤ Real.log y - Real.log x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  rw [sub_div, div_self hy.ne']
  linarith

/-- Lower bound on a pair of increments per unit increase of the index. -/
theorem paired_secants (hf : Row f g m) (hg : Row g f m) (j k b c : ℕ)
    (hb : 0 < b) (hc : 0 < c) :
    4 / (m + (j + b) + (k + c) + 2 : ℕ) ≤
      (Real.log (f (j + b)) - Real.log (f j)) / b +
      (Real.log (g (k + c)) - Real.log (g k)) / c := by
  let N := (j + b) + (k + c)
  let L := (f N + g N) / (2 * (N : ℝ) + m + 2)
  have hL : 0 < L := div_pos (add_pos (hf.pos _) (hg.pos _)) (by positivity)
  have hLf : L ≤ rowDifference f N := hf.slope N
  have hLg : L ≤ rowDifference g N := by
    rw [show L = (g N + f N) / (2 * (N : ℝ) + m + 2) by unfold L; rw [add_comm (g N)]]
    exact hg.slope N
  let X := f (j + b)
  let Y := g (k + c)
  have hX : 0 < X := hf.pos _
  have hY : 0 < Y := hg.pos _
  have hsum : X + Y ≤ (m + (j + b) + (k + c) + 2 : ℕ) * L := by
    have h₁ := hf.increase hLf (j := j + b) (k := k + c) le_rfl
    have h₂ := hg.increase hLg (j := k + c) (k := j + b) (by unfold N; omega)
    rw [add_comm (k + c)] at h₂
    have he : L * (2 * (N : ℝ) + m + 2) = f N + g N := div_mul_cancel₀ _ (by positivity)
    unfold N at he
    unfold X Y
    push_cast at *
    linarith
  have part {f g : ℕ → ℝ} (h : Row f g m) (hf' : L ≤ rowDifference f N)
      {j b : ℕ} (hb : 0 < b) (hN : j + b ≤ N) :
      L / f (j + b) ≤ (Real.log (f (j + b)) - Real.log (f j)) / b := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (by linarith [h.increase hf' hN]) (h.pos _).le).trans
      (log_increase (h.pos j) (h.pos (j + b)))
  calc
    _ ≤ 4 * L / (X + Y) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith
    _ ≤ L / X + L / Y := by
      field_simp
      nlinarith [sq_nonneg (X - Y)]
    _ ≤ _ := add_le_add (part hf hLf hb (by unfold N; omega))
      (part hg hLg hc (by unfold N; omega))

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end
