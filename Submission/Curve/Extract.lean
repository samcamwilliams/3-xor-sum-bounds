/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.Rank
import Submission.OAI.LinearAlgebra.SpectralBooks.StrassenRank
import Submission.OAI.LinearAlgebra.SpectralBooks.SiteRankFunctional
import Submission.OAI.LinearAlgebra.SpectralBooks.GroupedPower
import Submission.OAI.LinearAlgebra.SpectralBooks.SiteTensor.DiagonalEmbedding

namespace Boost.Curve

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

private theorem clearEntries {ι : Type} [Fintype ι] (f : ι → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ g : ι → ℤ, ∀ x, (g x : ℚ) = d * f x := by
  let d := ∏ x, (f x).den
  refine ⟨d, Finset.prod_pos (fun x _ => (f x).den_pos),
    fun x => ↑(d / (f x).den) * (f x).num, ?_⟩
  intro x
  have hd : (f x).den ∣ d := Finset.dvd_prod_of_mem (fun y => (f y).den) (Finset.mem_univ x)
  have hq : (f x).num = ((f x).den : ℚ) * f x := by
    rw [mul_comm]
    exact (div_eq_iff (by exact_mod_cast (f x).den_ne_zero : ((f x).den : ℚ) ≠ 0)).mp
      (f x).num_div_den
  rw [Int.cast_mul, Int.cast_natCast, hq, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hd]

private theorem cheapOfRat {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (T : X → Y → Z → ℤ) {r : ℕ} (a : X → Fin r → ℚ) (b : Y → Fin r → ℚ)
    (c : Z → Fin r → ℚ) (h : ∀ x y z, (T x y z : ℚ) = ∑ i, a x i * b y i * c z i) :
    Offset.Cheap T r := by
  obtain ⟨A, hA, a', ha⟩ := clearEntries (Function.uncurry a)
  obtain ⟨B, hB, b', hb⟩ := clearEntries (Function.uncurry b)
  obtain ⟨C, hC, c', hc⟩ := clearEntries (Function.uncurry c)
  refine ⟨A * B * C, by positivity, fun i x => a' (x, i), fun i y => b' (y, i),
    fun z i => c' (z, i), ?_⟩
  intro x y z
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_sum, Int.cast_mul, ha, hb, hc, Function.uncurry_apply_pair,
    Int.cast_natCast, Nat.cast_mul, h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ac_rfl

private theorem powerBound (S : TensorClass.{0} (Fin 3) ℚ) (r : ℕ)
    (h : ∀ f : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) ℚ → _ → Prop),
      (f.val S : ℝ) < r) :
    ∃ k : ℕ, 0 < k ∧ S ^ k ≤ ofRaw (Raw.diagonal (Fin 3) ℚ (Fin (r ^ k))) := by
  obtain ⟨f, hf⟩ := exists_spectral_value_eq_asymptoticRank S
  have hlt : SiteTensor.asymptoticRank S < r := hf ▸ h f
  unfold SiteTensor.asymptoticRank at hlt
  obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt hlt
  have hr := pow_le_pow_left₀ (by positivity) hn.le (n + 1)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_succ,
    inv_mul_cancel₀ (by positivity : (n + 1 : ℝ) ≠ 0), Real.rpow_one] at hr
  have hrank : rank (S ^ (n + 1)) ≤ r ^ (n + 1) := by exact_mod_cast hr
  refine ⟨n + 1, Nat.succ_pos _, (le_rank _).trans ?_⟩
  rw [← ofRaw_diagonal_fin_eq_natCast (Fin 3) ℚ]
  exact Raw.diagonal_restricts_of_embedding (Fin 3) ℚ (Fin.castLEEmb hrank)

private def tuple {D : Fin 3 → Type} (x : D 0) (y : D 1) (z : D 2) : ∀ i, D i :=
  Fin.cons x (Fin.cons y (Fin.cons z (fun i => i.elim0)))

theorem extract {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty B] [Nonempty C] (T : A → B → C → ℤ) (r : ℕ)
    (h : ∀ f : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) ℚ → _ → Prop),
      (f.val (ofRaw (ofThree (fun x y z => (T x y z : ℚ)))) : ℝ) < r) :
    ∃ k : ℕ, 0 < k ∧ Offset.Cheap (fun (x : Fin k → A) (y : Fin k → B) (z : Fin k → C) =>
      ∏ t, T (x t) (y t) (z t)) (r ^ k) := by
  let S := ofThree (fun x y z => (T x y z : ℚ))
  obtain ⟨k, hk, hpow⟩ := powerBound (ofRaw S) r h
  rw [← ofRaw_groupedPower k S.coeff, ofRaw_le_iff] at hpow
  obtain ⟨M, hM⟩ := hpow
  refine ⟨k, hk, cheapOfRat _ (M 0) (M 1) (M 2) ?_⟩
  intro x y z
  let : DecidableEq (Fin 3) := fun i j => Classical.propDecidable (i = j)
  have heq := hM (tuple (D := fun i => Fin k → S.Leg i) x y z)
  simp only [Raw.diagonal, Finset.sum_mul, ite_mul, one_mul, zero_mul] at heq
  rw [Finset.sum_comm] at heq
  simp only [Finset.sum_ite_eq', Fin.prod_univ_three] at heq
  rw [Int.cast_prod]
  refine heq.trans (Finset.sum_congr rfl ?_)
  intro i _
  exact if_pos (Finset.mem_univ _)

end Boost.Curve
