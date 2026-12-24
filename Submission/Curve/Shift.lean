/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Curve.Plane

noncomputable section
open scoped Classical
namespace Boost.Curve.Plane
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

variable {X : Type} [MetricSpace X] (P : SpectralPlacementPrices ℚ X)
  (D : Chart X) {I : Type} [Fintype I] [Nonempty I]

def cost (S : I → Pt) := P.diagonal (Finset.univ.image (D.f ∘ S))

theorem blend {A B C : I → Pt} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ i, 0 ≤ (A i).2) (hb : ∀ i, 0 ≤ (B i).2)
    (hc : ∀ i, C i - A i = t • (B i - A i)) :
    cost P D C ≤ (1-t) * cost P D A + t * cost P D B := by
  let bot := fun _ : I => false
  let top := fun _ : I => true
  let μ := fun v : I → Bool => (if v = bot then 1-t else 0) + if v = top then t else 0
  have hμ : ∀ v, 0 ≤ μ v := by
    intro v
    unfold μ
    split_ifs <;> linarith [ht.1,ht.2]
  have hm : ∑ v, μ v = 1 := by simp [μ, Finset.sum_add_distrib]
  have hh : ∀ i, (∑ v : I → Bool, if v i then μ v else 0) = t := by
    intro i
    rw [Finset.sum_eq_single top]
    · have ne : top ≠ bot := by intro e; simpa [top,bot] using congrFun e i
      simp [μ, ne, show top i = true from rfl]
    · intro v _ hv
      by_cases e : v = bot
      · subst v; simp [bot]
      simp [μ,hv,e]
    · simp
  have pos (i : I) : 0 ≤ (C i).2 := by
    have h : (C i).2 - (A i).2 = t * ((B i).2 - (A i).2) := congrArg Prod.snd (hc i)
    linarith [mul_nonneg (sub_nonneg.mpr ht.2) (ha i), mul_nonneg ht.1 (hb i)]
  have H := P.joint_convexity (SiteTensor.Raw.diagonal I ℚ (Fin 2))
    (D.f ∘ A) (D.f ∘ C) (D.f ∘ B) (fun _ => t) (fun _ => ht)
    (fun i => (same D (pos i) (ha i) (hb i) (ha i) ht.1 (hc i)).trans
      (congrArg (t * ·) (dist_comm _ _)))
    (fun i => same D (pos i) (hb i) (ha i) (hb i) (sub_nonneg.mpr ht.2)
      (by rw [← sub_add_sub_cancel (C i) (A i) (B i),hc]; module)) μ hμ hm hh
  simpa [μ,add_mul,ite_mul, Finset.sum_add_distrib, top,bot, P.price_binaryDiagonal_eq, cost,
    Function.comp_def] using H

theorem slide (S : I → Pt) (hs : ∀ i, 0 ≤ (S i).2) (v : Pt) (hv : 0 ≤ v.2) :
    cost P D (fun i => S i + v) ≤ cost P D S := by
  let F (r : ℝ) (i : I) := S i + r • v
  have p {r : ℝ} (hr : 0 ≤ r) (i) : 0 ≤ (F r i).2 := add_nonneg (hs i) (mul_nonneg hr hv)
  let j : I := Classical.arbitrary I
  let B := ∑ i, dist (D.f (S i)) (D.f (S j))
  have upper (r : ℝ) (hr : 0 ≤ r) : cost P D (F r) ≤ B := by
    have h := P.diagonal_transport (D.f ∘ F r) (fun _ : I => D.f (F r j))
    have he (i : I) : dist (D.f (F r i)) (D.f (F r j)) = dist (D.f (S i)) (D.f (S j)) := by
      simpa using same D (p hr i) (p hr j) (hs i) (hs j) (show (0:ℝ) ≤ 1 by norm_num)
        (by simp [F])
    rw [show Finset.univ.image (fun _ : I => D.f (F r j)) = {D.f (F r j)} by ext; simp [eq_comm],
      P.diagonal_singleton,
      Real.dist_eq, sub_zero] at h
    apply (le_abs_self _).trans
    simpa only [Function.comp_apply,he,B,cost] using h
  by_contra! h
  let L := cost P D (fun i => S i + v)
  have hl : 0 < L - cost P D S := sub_pos.mpr h
  let r := 1 + |B - cost P D S| / (L - cost P D S)
  have hr : 1 ≤ r := le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hl.le)
  have hp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hn : B - cost P D S < r * (L - cost P D S) := by
    unfold r
    rw [add_mul,one_mul, div_mul_cancel₀ _ hl.ne']
    linarith [le_abs_self (B - cost P D S)]
  have m : L ≤ (1 - r⁻¹) * cost P D S + r⁻¹ * cost P D (F r) :=
    blend P D ⟨by positivity, inv_le_one_of_one_le₀ hr⟩ hs (p hp.le)
      (fun i => by simp [F,smul_smul,hp.ne'])
  have n := mul_le_mul_of_nonneg_left m hp.le
  rw [mul_add,← mul_assoc, mul_sub, mul_one, mul_inv_cancel₀ hp.ne',← mul_assoc,
    mul_inv_cancel₀ hp.ne'] at n
  linarith [upper r hp.le]

end Boost.Curve.Plane
