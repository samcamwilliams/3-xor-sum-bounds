/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.OAI.LinearAlgebra.MatrixExponent.UpperBound
import Submission.OAI.LinearAlgebra.SpectralBooks.SiteWireClasses
import Submission.OAI.LinearAlgebra.SpectralBooks.PlacementDiagonal
import Submission.OAI.LinearAlgebra.SpectralBooks.RawPriceTransport
import Mathlib.Analysis.SpecificLimits.Basic

namespace Boost.Curve

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.MatrixExponent.Rectangle OAI.MatrixMultiplication.Foundation
open Filter Topology
open scoped NNReal

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) ℚ → _ → Prop))

private theorem pair_log {s t : Fin 3} (hst : s ≠ t) {q : ℕ} (hq : 0 < q) :
    Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal ℚ {s,t} (Fin q))) : ℝ) =
      rawWireDistance φ 1 s t * Real.logb 2 q := by
  let σ : Fin 2 ↪ Fin 3 := ⟨![s,t], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hst, Ne.symm hst]⟩
  have hσ (i : Fin 3) : i ∈ ({s,t} : Finset (Fin 3)) ↔ ∃ j, σ j = i := by
    rw [Fin.exists_fin_two, Finset.mem_insert, Finset.mem_singleton]
    exact or_congr eq_comm eq_comm
  have he := Raw.ofRaw_group_diagonal_eq_mask (K := ℚ) σ {s,t} hσ (Fin 2)
  rw [maskDiagonal_log_price φ _ (Finset.insert_nonempty _ _) hq, rawWireDistance,
    rawLogPrice, one_mul, ← he]
  rfl

private theorem price_rank {i j k r : ℕ} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hr : RankLE ℚ i j k r) :
    let d := rawWireDistance φ 1
    d 0 1 * Real.logb 2 k + d 1 2 * Real.logb 2 j + d 2 0 * Real.logb 2 i ≤
      Real.logb 2 r := by
  let ψ := rankFunctionalOfSpectrum φ
  have ht : Tensor.RankAtMost (matrixTensor ℚ k j i) r := by
    obtain ⟨A, B, C, h⟩ := hr
    refine ⟨A, B, fun l z => C l z.swap, ?_⟩
    funext x y z
    simp only [matrixTensor, Tensor.matrixCoefficients, Tensor.rankOne, h, Prod.snd_swap,
      Prod.fst_swap]
    congr 1
    rw [eq_comm (a := z.2)]
    apply propext
    tauto
  let v (s t : Fin 3) (q : ℕ) := (φ.val (ofRaw (Raw.maskDiagonal ℚ {s,t} (Fin q))) : ℝ)
  have hv (s t : Fin 3) {q : ℕ} (hq : 0 < q) : 0 < v s t q := by
    let : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
    have hne := Raw.maskDiagonal_ne_zero (K := ℚ) {s,t} (Finset.insert_nonempty _ _) (Fin q)
    exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue φ _ hne)
  have hvalue : v 0 1 k * v 1 2 j * v 2 0 i ≤ r := by
    have h := ψ.le_of_rankAtMost ht
    rw [matrixTensor_eq_wireProduct, ψ.pullback_equiv, ψ.product, ψ.product] at h
    unfold v
    rw [← ofRaw_ofThree_wire12, ← ofRaw_ofThree_wire23, ← ofRaw_ofThree_wire31]
    exact_mod_cast h
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (mul_pos (mul_pos (hv 0 1 hk) (hv 1 2 hj)) (hv 2 0 hi)) hvalue
  rw [Real.logb_mul (mul_pos (hv 0 1 hk) (hv 1 2 hj)).ne' (hv 2 0 hi).ne',
    Real.logb_mul (hv 0 1 hk).ne' (hv 1 2 hj).ne'] at hlog
  unfold v at hlog
  rw [pair_log φ (by decide) hk, pair_log φ (by decide) hj, pair_log φ (by decide) hi] at hlog
  exact hlog

private theorem price_exponent (a b c : ℕ) :
    let d := rawWireDistance φ 1
    d 0 1 * c + d 1 2 * b + d 2 0 * a ≤ exponent ℚ a b c := by
  dsimp only
  by_contra! h
  obtain ⟨n, r, hn, hr, hs⟩ := (exponent_lt_iff_rank (by positivity) (by positivity)
    (by positivity)).mp h
  have hside (m : ℕ) : side n m = n ^ m := by
    rw [side, Real.rpow_natCast, ← Nat.cast_pow, Nat.ceil_natCast]
  rw [hside, hside, hside] at hr
  have hn' : 0 < n := by omega
  have hr' : (0 : ℝ) < r := by
    exact_mod_cast (Nat.mul_pos (pow_pos hn' a) (pow_pos hn' b)).trans_le (hr.area (by positivity))
  have hlog := (price_rank φ (by positivity) (by positivity) (by positivity) hr).trans_lt
    (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hr' hs)
  simp only [Nat.cast_pow, Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos
    (by positivity : (0 : ℝ) < n)] at hlog
  linarith only [hlog]

private theorem cop_nat (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let d := rawWireDistance φ 1
    4 * ((y : ℝ)*z*d 1 2 + (z : ℝ)*x*d 2 0 + (x : ℝ)*y*d 0 1) ≤ ((x : ℝ)+y+z)^2 := by
  have h := price_exponent φ (z*x) (z*y) (x*y)
  push_cast at h
  have h' := h.trans (discrete_bound ℚ z x y hz hx hy)
  dsimp only
  linarith only [h']

theorem COP :
    let d : Fin 3 → Fin 3 → ℝ := rawWireDistance φ 1
    ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      4 * (y*z*d 1 2 + z*x*d 2 0 + x*y*d 0 1) ≤ (x+y+z)^2 := by
  intro d x y z hx hy hz
  let N (t : ℝ) (n : ℕ) := ⌊t * n⌋₊ + 1
  have approx {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun n : ℕ => (N t n : ℝ) / n) atTop (𝓝 t) := by
    have h := ((tendsto_nat_floor_mul_div_atTop ht).comp tendsto_natCast_atTop_atTop).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [N, Nat.cast_add, Nat.cast_one, add_div, Function.comp_def, add_zero] using h
  have tx := approx hx
  have ty := approx hy
  have tz := approx hz
  refine le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul
    ((((ty.mul tz).mul_const (d 1 2)).add ((tz.mul tx).mul_const (d 2 0))).add
      ((tx.mul ty).mul_const (d 0 1)))) (((tx.add ty).add tz).pow 2) ?_
  intro n
  have h := cop_nat φ (N x n) (N y n) (N z n) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)
  dsimp only [d]
  convert div_le_div_of_nonneg_right h (sq_nonneg (n : ℝ)) using 1 <;> ring

end Boost.Curve
