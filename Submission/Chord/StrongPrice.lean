/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Curve.LogPrice

noncomputable section
open scoped Classical
namespace Boost.Chord
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open Filter Topology UniformSpace SiteTensor

variable {X : Type} [MetricSpace X]

private theorem radial_price (P : SpectralPlacementPrices ℚ X) (h : CATZero X) (o : X)
    {I : Type} [Fintype I] (T : Raw.{0} I ℚ) (p : I → X) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    P.price T (fun j => CATZero.segment h o (p j) t) ≤ t * P.price T p := by
  let μ (x : I → Bool) := (if x = (fun _ => true) then t else 0) +
    (if x = (fun _ => false) then 1-t else 0)
  have hμ (x) : 0 ≤ μ x := by
    unfold μ
    exact add_nonneg (ite_nonneg ht.1 le_rfl) (ite_nonneg (sub_nonneg.mpr ht.2) le_rfl)
  have hmass : ∑ x, μ x = 1 := by simp [μ, Finset.sum_add_distrib]
  have hsum (f : (I → Bool) → ℝ) : ∑ x, μ x * f x =
      t * f (fun _ => true) + (1-t) * f (fun _ => false) := by
    simp [μ, add_mul, ite_mul, Finset.sum_add_distrib]
  have hmarg (j : I) : (∑ x, if x j then μ x else 0) = t := by
    simpa [mul_ite] using hsum (fun x => if x j then 1 else 0)
  refine (P.joint_convexity T (fun _ => o) _ p (fun _ => t) (fun _ => ht)
    (fun j => (dist_comm _ _).trans (CATZero.segment_left h o (p j) ht))
    (fun j => CATZero.segment_right h o (p j) ht) μ hμ hmass hmarg).trans_eq ?_
  rw [hsum]
  simp [P.collapsed]

private theorem iterated_limit {f : ℕ × ℕ → ℝ} {g : ℕ → ℝ} {a : ℝ}
    (hin : ∀ n, Tendsto (fun k => f (n,k)) atTop (𝓝 (g n)))
    (hout : Tendsto g atTop (𝓝 a)) : Tendsto f (atTop.curry atTop) (𝓝 a) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  rw [eventually_curry_iff]
  filter_upwards [Metric.tendsto_nhds.mp hout ε hε] with n hn
  exact (hin n).eventually (Metric.isOpen_ball.mem_nhds (show g n ∈ Metric.ball a ε from hn))

private theorem radial_net (h : CATZero X) (o : X) :
    ∃ (u : Ultrafilter (ℕ × ℕ)) (s : ℕ × ℕ → ℝ)
      (f : ℕ × ℕ → TangentCone h o → X),
      (∀ i, 0 < s i) ∧ (∀ i, s i ≤ 1) ∧
      (∀ p q, Tendsto (fun i => dist (f i p) (f i q) / s i) (u : Filter (ℕ × ℕ))
        (𝓝 (dist p q))) ∧
      ∀ x, Tendsto (fun i => dist (f i (TangentCone.log h o x))
        (CATZero.segment h o x (s i)) / s i) (u : Filter (ℕ × ℕ)) (𝓝 0) := by
  let L : Filter (ℕ × ℕ) := atTop.curry atTop
  have : L.NeBot := by
    rw [neBot_iff, Ne, ← empty_mem_iff_bot]
    intro he
    obtain ⟨_, hn⟩ := (mem_curry_iff.mp he).exists
    obtain ⟨_, hk⟩ := hn.exists
    exact hk
  let u := Ultrafilter.of L
  choose r hr using fun (p : TangentCone h o) (n : ℕ) =>
    Completion.denseRange_coe.exists_dist_lt p (TangentCone.shrink_pos n)
  have hlim (p : TangentCone h o) : Tendsto (fun n => (r p n : TangentCone h o)) atTop (𝓝 p) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [(tendsto_nhds_of_tendsto_nhdsWithin TangentCone.shrink_tendsto).eventually
      (gt_mem_nhds hε)] with n hn
    rw [dist_comm]
    exact (hr p n).trans hn
  let s (i : ℕ × ℕ) := TangentCone.shrink i.2
  let f (i : ℕ × ℕ) (p : TangentCone h o) := TangentCone.atScale h o (s i) (r p i.1)
  refine ⟨u, s, f, fun i => TangentCone.shrink_pos _, ?_, ?_, ?_⟩
  · intro i
    exact div_le_self zero_le_one (by simp)
  · intro p q
    apply Tendsto.mono_left _ (Ultrafilter.of_le L)
    refine iterated_limit (g := fun n => dist (r p n) (r q n))
      (fun n => TangentCone.approxDist_tendsto h o (r p n) (r q n)) ?_
    simpa only [Completion.dist_eq] using (hlim p).dist (hlim q)
  · intro x
    let p := TangentCone.log h o x
    apply Tendsto.mono_left _ (Ultrafilter.of_le L)
    refine iterated_limit (g := fun n => dist (r p n) (TangentRay.log h o x)) ?_ ?_
    · intro n
      have hx := TangentCone.approxDist_tendsto h o (r p n) (TangentRay.log h o x)
      unfold TangentCone.approxDist at hx
      simpa [TangentCone.atScale, TangentRay.log, f, s, p] using hx
    · have hd := (hlim p).dist (tendsto_const_nhds (x := p))
      rw [dist_self] at hd
      simpa only [p, TangentCone.log, Completion.dist_eq] using hd

def ConePrice4 : Prop := ∀ {X : Type} [MetricSpace X] (P : SpectralPlacementPrices ℚ X)
    (h : CATZero X) (o : X), ∃ Q : SpectralPlacementPrices ℚ (TangentCone h o),
    ∀ a b c d : X, Q.diagonal {TangentCone.log h o a, TangentCone.log h o b,
      TangentCone.log h o c, TangentCone.log h o d} ≤ P.diagonal {a,b,c,d}

theorem cone_price4 : ConePrice4 := by
  intro X inst P h o
  obtain ⟨u, s, f, hs, hs1, hd, hlog⟩ := radial_net h o
  let Q := P.blowup u s hs f (TangentCone.vertex h o) hd
  refine ⟨Q, ?_⟩
  intro a b c d
  let p : Fin 4 → X := ![a,b,c,d]
  let q := TangentCone.log h o ∘ p
  let T := Raw.diagonal (Fin 4) ℚ (Fin 2)
  have hp : Tendsto (fun i => P.price T (f i ∘ q) / s i) (u : Filter (ℕ × ℕ))
      (𝓝 (Q.price T q)) :=
    SpectralPlacementPrices.tendsto_blowupFamily_price (fun _ => P) u s hs f
      (TangentCone.vertex h o) hd T q
  let z (i : ℕ × ℕ) (j : Fin 4) := CATZero.segment h o (p j) (s i)
  have he : Tendsto (fun i => ∑ j, dist ((f i ∘ q) j) (z i j) / s i)
      (u : Filter (ℕ × ℕ)) (𝓝 0) := by
    simpa only [Finset.sum_const_zero, Function.comp_apply, q, z] using
      tendsto_finsetSum Finset.univ (fun j _ => hlog (p j))
  have hbound : Q.price T q ≤ P.price T p + 0 := by
    apply le_of_tendsto_of_tendsto hp (tendsto_const_nhds.add he)
    refine Eventually.of_forall fun i => ?_
    have hr : P.price T (z i) ≤ s i * P.price T p :=
      radial_price P h o T p ⟨(hs i).le, hs1 i⟩
    have ht := P.diagonal_transport (f i ∘ q) (z i)
    rw [← P.price_binaryDiagonal_eq, ← P.price_binaryDiagonal_eq, Real.dist_eq] at ht
    have ht' := (le_abs_self _).trans ht
    dsimp only
    rw [← Finset.sum_div, div_le_iff₀ (hs i), add_mul, div_mul_cancel₀ _ (hs i).ne']
    unfold T at hr ⊢
    linarith only [hr, ht']
  have hu : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  unfold T at hbound
  rw [Q.price_binaryDiagonal_eq, P.price_binaryDiagonal_eq] at hbound
  simpa [hu, q, p] using hbound

end Boost.Chord
