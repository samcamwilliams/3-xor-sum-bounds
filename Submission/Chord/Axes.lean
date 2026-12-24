/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.AxesGram
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
open OAI.HyperbolicObstruction
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace Boost.Chord

namespace Axes

private theorem data_psd {X : Type} [MetricSpace X] {o a b c : X} (F : Coords → X)
    (hd : ∀ r s : Coords, 0 ≤ r 2 → 0 ≤ s 2 → dist (F r) (F s) ^ 2 =
      (r - s) ⬝ᵥ (data o a b c) *ᵥ (r - s)) : (data o a b c).PosSemidef := by
  have hp (r : Coords) (hr : 0 ≤ r 2) : 0 ≤ r ⬝ᵥ (data o a b c) *ᵥ r := by
    have hsq := sq_nonneg (dist (F r) (F 0))
    rwa [hd r 0 hr le_rfl, sub_zero] at hsq
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    fin_cases i <;> fin_cases j <;> rfl
  · intro r
    rw [star_trivial]
    rcases le_total 0 (r 2) with hr | hr
    · exact hp r hr
    · simpa only [Matrix.mulVec_neg, neg_dotProduct_neg] using hp (-r) (neg_nonneg.mpr hr)

private theorem euclidean_chart {G : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : G.PosSemidef) (hd : 0 < G.det) :
    ∃ e : Coords ≃ₗ[ℝ] E, ∀ r : Coords, ‖e r‖ ^ 2 = r ⬝ᵥ G *ᵥ r := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hg.nonneg
  have hu : IsUnit B := by
    rw [hB, Matrix.det_mul] at hd
    exact (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hd.ne'))
  let L : Coords ≃ₗ[ℝ] Coords := LinearEquiv.ofBijective (Matrix.toLin' B)
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu, Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩
  refine ⟨L.trans (WithLp.linearEquiv 2 ℝ Coords).symm, ?_⟩
  intro r
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  change (B *ᵥ r) ⬝ᵥ star (B *ᵥ r) = _
  rw [hB, Matrix.star_eq_conjTranspose, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec r,
    Matrix.vecMul_conjTranspose, star_trivial, star_trivial, star_trivial]

private theorem coord_normal (e : Coords ≃ₗ[ℝ] E) : ∃ n : E, ∀ x, ⟪n,x⟫ = e.symm x 2 := by
  let coord : Coords →ₗ[ℝ] ℝ := LinearMap.proj 2
  let l := LinearMap.toContinuousLinearMap (coord.comp e.symm.toLinearMap)
  refine ⟨(InnerProductSpace.toDual ℝ E).symm l, fun x => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

end Axes

open Axes

theorem axes : Axes := by
  intro X inst h T o z a b c t ht ht' hoz hab ha hb hc hc' hdet
  obtain ⟨P, hpo, hpa, hpb, hpc, hrep⟩ := representations T h ht ht' hoz hab ha hb hc hc'
  obtain ⟨F, hfo, hfa, hfb, hfc, hd⟩ := cone_chart hpo hpa hpb hpc hrep
  obtain ⟨e, he⟩ := euclidean_chart (data_psd F hd) hdet
  obtain ⟨n, hn⟩ := coord_normal e
  refine ⟨fun x => F (e.symm x), n, e ![1,0,0], e ![0,1,0], e ![0,0,1],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v hu hv
    rw [hn] at hu hv
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [hd _ _ hu hv, ← he, map_sub, e.apply_symm_apply, e.apply_symm_apply, dist_eq_norm]
  · rw [hn, e.symm_apply_apply]; exact le_rfl
  · rw [hn, e.symm_apply_apply]; exact le_rfl
  · rw [hn, e.symm_apply_apply]; exact zero_le_one
  · simpa only [map_zero] using hfo
  · simpa only [e.symm_apply_apply] using hfa
  · simpa only [e.symm_apply_apply] using hfb
  · simpa only [e.symm_apply_apply] using hfc

end Boost.Chord
