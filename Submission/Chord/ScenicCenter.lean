/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Curve.Center

noncomputable section
open scoped Classical
namespace Boost.Chord
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open CATZero Filter Topology

variable {X : Type} [MetricSpace X]

private theorem price_closed (P : SpectralPlacementPrices ℚ X) (a b c : X) :
    IsClosed {x | P.diagonal {x,a,b,c} ≤ 1} := by
  have hl : LipschitzWith 1 (fun x => P.diagonal {x,a,b,c}) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hu : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide
    have hd := P.diagonal_transport ![x,a,b,c] ![y,a,b,c]
    rw [Fin.sum_univ_four] at hd
    simpa [hu] using hd
  exact isClosed_le hl.continuous continuous_const

private theorem interpolate (P : SpectralPlacementPrices ℚ X) {I : Type} [Fintype I] [Nonempty I]
    (x z y : I → X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : ∀ j, dist (z j) (x j) = t * dist (x j) (y j))
    (hy : ∀ j, dist (z j) (y j) = (1-t) * dist (x j) (y j)) :
    P.diagonal (Finset.univ.image z) ≤ t * P.diagonal (Finset.univ.image y) +
      (1-t) * P.diagonal (Finset.univ.image x) := by
  let μ (v : I → Bool) := (if v = (fun _ => true) then t else 0) +
    (if v = (fun _ => false) then 1-t else 0)
  have hμ (v) : 0 ≤ μ v := by
    unfold μ
    exact add_nonneg (ite_nonneg ht.1 le_rfl) (ite_nonneg (sub_nonneg.mpr ht.2) le_rfl)
  have hmass : ∑ v, μ v = 1 := by simp [μ, Finset.sum_add_distrib]
  have hsum (f : (I → Bool) → ℝ) : ∑ v, μ v * f v =
      t * f (fun _ => true) + (1-t) * f (fun _ => false) := by
    simp [μ, add_mul, ite_mul, Finset.sum_add_distrib]
  have hmarg (j : I) : (∑ v, if v j then μ v else 0) = t := by
    simpa [mul_ite] using hsum (fun v => if v j then 1 else 0)
  have H := P.joint_convexity (SiteTensor.Raw.diagonal I ℚ (Fin 2))
    x z y (fun _ => t) (fun _ => ht) hx hy μ hμ hmass hmarg
  rw [hsum] at H
  simpa [P.price_binaryDiagonal_eq] using H

private theorem price_segment (P : SpectralPlacementPrices ℚ X) (h : CATZero X) (a b c : X)
    {x y : X} (hx : P.diagonal {x,a,b,c} ≤ 1) (hy : P.diagonal {y,a,b,c} ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : P.diagonal {segment h x y t,a,b,c} ≤ 1 := by
  have H := interpolate P ![x,a,b,c] ![segment h x y t,a,b,c] ![y,a,b,c] ht
    (by intro j; fin_cases j <;> simp [dist_comm _ x, segment_left h x y ht])
    (by intro j; fin_cases j <;> simp [segment_right h x y ht])
  have hu : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  have bd : t * P.diagonal {y,a,b,c} + (1-t) * P.diagonal {x,a,b,c} ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left hy ht.1,
      mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2)]
  refine le_trans ?_ bd
  simpa [hu] using H

private theorem project [CompleteSpace X] (h : CATZero X) (o : X) (S : Set X)
    (closed : IsClosed S) (hne : S.Nonempty)
    (conv : ∀ {x y}, x ∈ S → y ∈ S → ∀ {t}, t ∈ Set.Icc (0 : ℝ) 1 → segment h x y t ∈ S) :
    ∃ u ∈ S, ∀ x ∈ S, dist u x ^ 2 ≤ dist o x ^ 2 := by
  let : CompleteSpace S := closed.completeSpace_coe
  let : Nonempty S := hne.to_subtype
  let M (x y : S) : S := ⟨mid h x y, conv x.property y.property (by norm_num :
    (1/2 : ℝ) ∈ Set.Icc 0 1)⟩
  let f (x : S) := dist o (x : X) ^ 2
  have hf : Continuous f := by unfold f; fun_prop
  have hb : BddBelow (Set.range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,rfl⟩
    exact sq_nonneg _
  obtain ⟨u,hu⟩ := strongly_convex_minimum M f hf hb (fun x y => mid_cn h x y o)
  refine ⟨u,u.property,?_⟩
  intro x hx
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl : Tendsto (fun t : ℝ => (1-t)*dist (u : X) x ^ 2) (𝓝[>] 0)
      (𝓝 (dist (u : X) x ^ 2)) := by
    simpa using (ht.const_sub 1).mul_const (dist (u : X) x ^ 2)
  apply le_of_tendsto hl
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht'
  have ht0 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht'.1.le, ht'.2⟩
  have hc := (hu ⟨segment h u x t, conv u.property hx ht0⟩).trans (segment_cn h u x o ht0)
  dsimp only [f] at hc
  apply (mul_le_mul_iff_of_pos_left ht'.1).mp
  linarith only [hc, mul_nonneg ht'.1.le (sq_nonneg (dist o (u : X)))]

theorem scenic_center [CompleteSpace X] (P : SpectralPlacementPrices ℚ X) (h : CATZero X)
    (a b c : X) {l m n : ℝ} (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) (one : l+m+n = 1)
    (hp : P.diagonal {a,b,c} ≤ 1) :
    ∃ o : X, P.diagonal {o,a,b,c} ≤ 1 ∧ ∀ v : TangentCone h o,
      l * (TangentCone.coneData h o).pairing v (TangentCone.log h o a) +
      m * (TangentCone.coneData h o).pairing v (TangentCone.log h o b) +
      n * (TangentCone.coneData h o).pairing v (TangentCone.log h o c) ≤ 0 := by
  obtain ⟨o,hc⟩ := Curve.center h a b c l m n hl hm hn one
  refine ⟨o,?_,hc⟩
  let S := {x | P.diagonal {x,a,b,c} ≤ 1}
  have mem (x : X) (hx : x ∈ ({a,b,c} : Finset X)) : x ∈ S := by
    change P.diagonal (insert x {a,b,c}) ≤ 1
    rwa [Finset.insert_eq_of_mem hx]
  obtain ⟨u,hu,hproj⟩ := project h o S (price_closed P a b c) ⟨a,mem a (by simp)⟩
    (by intro x y hx hy t ht; exact price_segment P h a b c hx hy ht)
  have bound (x : X) (hx : x ∈ S) : dist o u ^ 2 / 2 ≤
      (TangentCone.coneData h o).pairing (TangentCone.log h o u) (TangentCone.log h o x) := by
    unfold ConeData.pairing
    rw [TangentCone.normSq_log, TangentCone.normSq_log]
    have he := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (TangentCone.dist_log_le h o u x)
    linarith only [he, hproj x hx]
  have hz : dist o u ^ 2 ≤ 0 := by
    linarith only [hc (TangentCone.log h o u), congrArg (· * dist o u ^ 2) one,
      mul_le_mul_of_nonneg_left (bound a (mem a (by simp))) hl.le,
      mul_le_mul_of_nonneg_left (bound b (mem b (by simp))) hm.le,
      mul_le_mul_of_nonneg_left (bound c (mem c (by simp))) hn.le]
  have heq : o = u := dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))
  rw [heq]
  exact hu

end Boost.Chord
