/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Tests
import Submission.Chord.Gauss
import Submission.Chord.Unique

noncomputable section
open MeasureTheory OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open scoped Classical Matrix RealInnerProductSpace

namespace Boost.Chord
open UniqueProof

private lemma triShift (a b c x : E) :
    four a b c x = tri (a-c) (b-c) x + ⟪c,x⟫ + gap a b c (-x) := by
  simp only [tri,four,gap,inner_neg_right,inner_sub_left]
  generalize ⟪a,x⟫ = r
  generalize ⟪b,x⟫ = s
  generalize ⟪c,x⟫ = t
  simp only [tri,min_def,max_def]
  split_ifs <;> linarith

private lemma centered {μ : Measure E} (hm : Calibrated μ) (c : E) : ∫ x, ⟪c,x⟫ ∂μ = 0 := by
  have aux : (fun x : E => ⟪c,x⟫) = fun x => tri c c x - tri (-c) (-c) x := by
    funext x
    simp only [tri,inner_neg_left,max_self,max_def]; split_ifs <;> linarith
  rw [aux, integral_sub (tri_int hm _ _) (tri_int hm _ _),hm.test,hm.test]
  simp

theorem frame_price : FramePrice := by
  rintro a b c h ⟨μ,hm,hf⟩
  obtain ⟨ν,hn,hg⟩ := gaussian
  have hgap : Integrable (fun x => gap a b c (-x)) ν := by
    simp only [gap, inner_neg_right]
    exact (integrable_zero E ℝ ν).sup ((inner_int hn a).neg.inf
      ((inner_int hn b).neg.inf (inner_int hn c).neg))
  rw [unique hm hn] at hf
  simp_rw [triShift] at hf
  have ht : Integrable (fun x => tri (a-c) (b-c) x + ⟪c,x⟫) ν := (tri_int hn _ _).add (inner_int hn _)
  rw [integral_add ht hgap, integral_add (tri_int hn _ _) (inner_int hn _),
    hn.test, centered hn, hg (fun x => gap a b c (-x)) (by unfold gap; fun_prop) (fun _ => le_max_left _ _)] at hf
  have he : (∫ x, kernel x * gap a b c (-x)) = ∫ x, kernel x * gap a b c x := by
    rw [← integral_neg_eq_self (fun x => kernel x * gap a b c x) volume]
    simp only [kernel,norm_neg]
  rw [he,sub_sub_sub_cancel_right] at hf
  rw [dist_comm c,dist_eq_norm,dist_eq_norm,dist_eq_norm]
  linarith

lemma gram_eq (a b c : E) : gram a b c = data 0 a b c := by
  have eq (x y : E) : (‖x‖^2+‖y‖^2-dist x y^2)/2 = ⟪x,y⟫ := by
    rw [dist_eq_norm,norm_sub_sq_real]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram,data,lengths,eq] <;>
    exact real_inner_comm _ _

private lemma momentScale (A : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) :
    moment (s • A) = s * moment A := by
  simp [moment,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_div_assoc',mul_assoc]

theorem moment_formula (G : Matrix (Fin 3) (Fin 3) ℝ) (h : Fin 3 → ℝ) :
    moment ((cols h)ᵀ * G⁻¹ * cols h) = dual G h / G.det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_mul, momentScale]
  exact (div_eq_inv_mul _ _).symm

lemma moment_pos {G : Matrix (Fin 3) (Fin 3) ℝ} (hg : G.PosDef)
    {h : Fin 3 → ℝ} (hh : ∀ i, 0 < h i) : 0 < moment ((cols h)ᵀ * G * cols h) := by
  let A := cols h
  let M := Aᵀ * G * A
  have hn : A *ᵥ (1 : V4) ≠ 0 := by
    have hp : 0 < ∑ i, h i := Finset.sum_pos (fun i _ => hh i) Finset.univ_nonempty
    intro eq
    have h0 := congrFun eq 0
    have hx : 0 < h 0 := hh 0
    rw [show (∑ i, h i) = _ from (Fin.sum_univ_succ h)] at hp
    simp [A,Matrix.mulVec,dotProduct,cols,Fin.sum_univ_succ] at h0 hp
    exact (ne_of_gt (by positivity)) h0
  have pos : 0 < (1 : V4) ⬝ᵥ (M *ᵥ (1 : V4)) := by
    have hm : Aᴴ = Aᵀ := by simp
    simpa only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,hm,star_one,M] using
      hg.dotProduct_mulVec_pos hn
  have pos' : 0 < ∑ i, ∑ j, M i j := by simpa [Matrix.mulVec,dotProduct] using pos
  have ps : M.PosSemidef := by simpa [M] using hg.posSemidef.conjTranspose_mul_mul_same A
  refine div_pos (pos'.trans_le ?_) (by norm_num)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  change M i j ≤ M i j * (if i = j then 2 else 1)
  split
  · subst j; exact le_mul_of_one_le_right ps.diag_nonneg (by norm_num)
  · simp

end Boost.Chord
