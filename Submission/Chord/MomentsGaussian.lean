/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.MomentsRadial

noncomputable section
open MeasureTheory Set

namespace Boost.Chord.Moments

def base (k : ℝ) (x : V4) := Real.exp (-k * (∑ i, x i)^2)

def quad (k : ℝ) (i j : Fin 4) (x : V4) := x i * x j * base k x

def coeff (i j : Fin 4) : ℝ := if i = j then 2 else 1

lemma coeff_pos (i j : Fin 4) : 0 < coeff i j := by unfold coeff; split <;> norm_num

lemma gaussian_radial {k : ℝ} (hk : 0 < k) (p : Fin 4 → ℕ) :
    (∫ x in Pos4, (∏ i, weight (p i) (x i)) * base k x) =
    let n := (∑ i, p i) + 3
    (k ^ (-((n : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((n : ℝ) + 1) / 2)) / n.factorial := by
  let n := (∑ i, p i) + 3
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (n : ℝ))
    (by norm_num) (by linarith [(Nat.cast_nonneg (α := ℝ) n)]) hk
  simp only [Real.rpow_natCast, Real.rpow_ofNat] at h
  have hr := radial_real (n := 3) p (f := fun r => Real.exp (-k * r^2)) (by fun_prop)
    (fun _ => (Real.exp_pos _).le)
  refine hr.trans ?_
  change (∫ s in Ici (0 : ℝ), weight n s * Real.exp (-k * s^2)) = _
  unfold weight
  simp_rw [div_mul_eq_mul_div, integral_Ici_eq_integral_Ioi, integral_div, h]
  rfl

lemma base_integral {k : ℝ} (hk : 0 < k) : (∫ x in Pos4, base k x) = 1 / (12 * k^2) := by
  have hg := Real.Gamma_nat_eq_factorial 1
  norm_num at hg
  have h := gaussian_radial hk (fun _ => 0)
  norm_num [weight, Nat.factorial, Real.rpow_neg hk.le, Real.rpow_ofNat, hg] at h
  rw [h]
  ring

def deg (i j l : Fin 4) : ℕ := (if i = l then 1 else 0) + (if j = l then 1 else 0)

lemma deg_sum (i j : Fin 4) : ∑ l, deg i j l = 2 := by
  simp [deg, Finset.sum_add_distrib]

lemma deg_factorial (i j : Fin 4) :
    (∏ l, ((deg i j l).factorial : ℝ)) = coeff i j := by
  have h (l : Fin 4) : ((deg i j l).factorial : ℝ) = if i = l then coeff i j else 1 := by
    by_cases hi : i = l
    · subst l
      by_cases hj : i = j
      · subst j; norm_num [deg, coeff, Nat.factorial]
      · simp [deg, coeff, hj, Ne.symm hj]
    · by_cases hj : j = l <;> simp [deg, hi, hj]
  simp [h]

lemma prod_weight (i j : Fin 4) (x : V4) :
    (∏ l, weight (deg i j l) (x l)) = x i * x j / coeff i j := by
  simp only [weight, Finset.prod_div_distrib, deg_factorial]
  simp only [deg, pow_add, Finset.prod_mul_distrib]
  simp

lemma quad_integral {k : ℝ} (hk : 0 < k) (i j : Fin 4) :
    (∫ x in Pos4, quad k i j x) = coeff i j / (120 * k^3) := by
  have hg := Real.Gamma_nat_eq_factorial 2
  norm_num [Nat.factorial] at hg
  have h := gaussian_radial hk (deg i j)
  simp_rw [prod_weight, div_mul_eq_mul_div, integral_div, deg_sum] at h
  norm_num [Nat.factorial, Real.rpow_neg hk.le, Real.rpow_ofNat, hg] at h
  unfold quad
  rw [(div_eq_iff (coeff_pos i j).ne').mp h]
  ring

lemma base_int {k : ℝ} (hk : 0 < k) : IntegrableOn (base k) Pos4 := by
  apply Integrable.of_integral_ne_zero
  rw [base_integral hk]
  positivity

lemma quad_int {k : ℝ} (hk : 0 < k) (i j : Fin 4) : IntegrableOn (quad k i j) Pos4 := by
  apply Integrable.of_integral_ne_zero
  rw [quad_integral hk]
  exact (div_pos (coeff_pos i j) (by positivity)).ne'

end Boost.Chord.Moments
