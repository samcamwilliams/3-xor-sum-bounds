/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Curve.Chord
import Submission.Curve.Flat
import Submission.Chord.StrongPrice
import Submission.Chord.StrongClosed

noncomputable section
open scoped Classical
namespace Boost.Chord
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open Filter Topology Set MeasureTheory

variable {X : Type} [MetricSpace X]

private theorem chord_variation (h : CATZero X) (a b c : X) {t s d : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hd : HasDerivAt (fun u => dist (CATZero.segment h a b u) c ^ 2) d t) :
    CATZero.tangentPairing h (CATZero.segment h a b t) (CATZero.segment h a b s) c =
      (0 - d * (s - t)) / 2 := by
  let f := fun u => dist (CATZero.segment h a b u) c ^ 2
  let g := fun r : ℝ => (1 - r) * t + r * s
  have hg : HasDerivAt g (s - t) 0 := by
    rw [show s - t = -1 * t + 1 * s by ring]
    exact (((hasDerivAt_id' (0 : ℝ)).const_sub 1).mul_const t).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const s)
  have hf : HasDerivAt f d (g 0) := by simpa [g, f] using hd
  have hlim : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  have hsq : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using hlim.pow 2
  have hsq' : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsq, hpos.mono fun _ hr => sq_pos_of_pos hr⟩
  have hdiff := (hf.comp 0 hg).tendsto_slope_zero_right.comp hsq'
  let L := dist (CATZero.segment h a b t) (CATZero.segment h a b s) ^ 2
  have hzero : Tendsto (fun r : ℝ => r ^ 2 * L) (𝓝[>] 0) (𝓝 0) := by
    simpa using hsq.mul_const L
  apply tendsto_nhds_unique (CATZero.radialPairing_endpoint_tendsto h _ _ c)
  apply ((hzero.sub hdiff).div_const 2).congr'
  filter_upwards [hpos, hsq.eventually (ge_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
    with r hr hr1
  dsimp only [Function.comp_apply, smul_eq_mul, f, g, L, CATZero.radialPairing]
  rw [CATZero.segment_between h a b ht hs ⟨sq_nonneg r, hr1⟩,
    (CATZero.segment_spec h (CATZero.segment h a b t) c).2.1]
  simp only [zero_add, sub_zero, one_mul, zero_mul, add_zero]
  field_simp
  ring

private theorem radial_axis (h : CATZero X) (T : ConeData X) (u : X) :
    ∃ z : TangentCone h u,
      (TangentCone.coneData h u).Opposite (TangentCone.log h u T.vertex) z ∧
      ∀ x, (TangentCone.coneData h u).Parallel (TangentCone.log h u T.vertex) z
          (TangentCone.log h u x) ∧
        dist (TangentCone.log h u T.vertex) (TangentCone.log h u x) = dist T.vertex x := by
  have hm : CATZero.mid h T.vertex (T.scale 2 u) = u := by
    unfold CATZero.mid
    rw [T.segment_eq_add_scale h _ _ (by norm_num), T.scale_vertex (by norm_num),
      T.scale_mul (by norm_num) (by norm_num), show (1/2:ℝ)*2 = 1 by norm_num,
      T.scale_one, T.add_comm h, T.add_vertex]
  have hop := TangentCone.opposite_mid_logs h T.vertex (T.scale 2 u)
  rw [hm] at hop
  refine ⟨_, hop, fun x => ?_⟩
  have he : dist x (CATZero.mid h T.vertex (T.scale 2 u)) ^ 2 =
      (dist x T.vertex ^ 2 + dist x (T.scale 2 u) ^ 2) / 2 - dist T.vertex (T.scale 2 u) ^ 2 / 4 := by
    rw [hm, dist_comm x T.vertex, T.dist_sq x u, T.dist_sq x (T.scale 2 u),
      T.pairing_scale_right (by norm_num)]
    change _ = (T.normSq x + _) / 2 - T.normSq (T.scale 2 u) / 4
    rw [T.normSq_scale (by norm_num)]
    ring
  have hp := TangentCone.midpoint_equality_parallel h x T.vertex (T.scale 2 u) he
  rw [hm] at hp
  exact ⟨hp.1, (dist_comm _ _).trans (hp.2.1.trans (dist_comm _ _))⟩

private theorem tangent_bounds (fan : Fan) (P : SpectralPlacementPrices ℚ X)
    (h : CATZero X) (T : ConeData X) (o z a b c : X) {t : ℝ} (ht : 0 < t) (hu : t < 1)
    (hop : T.Opposite o z) (hpa : T.Parallel o z a) (hpb : T.Parallel o z b)
    (hpc : T.Parallel o z c) (hprice : P.diagonal {o,a,b,c} ≤ 1)
    (ha : T.normSq a = (t * dist a b) ^ 2)
    (hb : T.normSq b = ((1 - t) * dist a b) ^ 2)
    (hc : (1 - t) * T.pairing a c + t * T.pairing b c = 0) :
    dist b c + dist c a + dist a b ≤ 2 ∧
    (1 - t) * dist c a ^ 2 + t * dist b c ^ 2 =
      t * (1 - t) * dist a b ^ 2 + T.normSq c ∧
    test (data o a b c) (2 - (dist b c + dist c a + dist a b)) := by
  have hv : 0 < 1 - t := sub_pos.mpr hu
  have hab : T.Opposite (T.scale (1-t) a) (T.scale t b) := by
    constructor
    · rw [T.normSq_scale hv.le, T.normSq_scale ht.le, ha, hb]
      ring
    · rw [T.pairing_scale hv.le ht.le, T.normSq_scale hv.le, ConeData.pairing, ha, hb]
      ring
  have hpar : T.Parallel (T.scale (1-t) a) (T.scale t b) c := by
    rw [ConeData.Parallel, T.pairing_scale_left hv.le, T.pairing_scale_left ht.le]
    exact hc
  refine ⟨?_, ?_, fan P h T o z a b c t ht hu hop hab hpa hpb hpc hpar hprice⟩
  · have he := Curve.flat P h T _ _ _ hab hpar (1-t)⁻¹ t⁻¹ (by positivity) (by positivity)
    rw [T.scale_mul (inv_nonneg.mpr hv.le) hv.le, T.scale_mul (inv_nonneg.mpr ht.le) ht.le,
      inv_mul_cancel₀ hv.ne', inv_mul_cancel₀ ht.ne', T.scale_one, T.scale_one] at he
    have hm : P.diagonal {a,b,c} ≤ 1 := (P.diagonal_mono (Finset.subset_insert _ _)).trans hprice
    rw [dist_comm c a]
    linarith
  · rw [dist_comm c a, T.dist_sq a c, T.dist_sq b c, ha, hb]
    linear_combination -2 * hc

private theorem strong_regular (fan : Fan) (P : SpectralPlacementPrices ℚ X)
    (h : CATZero X) (D : ConeData X) (a b c : X) {t d : ℝ} (ht : 0 < t) (hu : t < 1)
    (hprice : P.diagonal {D.vertex,a,b,c} ≤ 1)
    (hd : HasDerivAt (fun u => dist (CATZero.segment h a b u) c ^ 2) d t) :
    ∃ p q : ℝ, 0 ≤ p ∧ p ≤ dist b c ∧ 0 ≤ q ∧ q ≤ dist c a ∧
      p + q + dist a b ≤ 2 ∧
      (1-t)*q^2 + t*p^2 = t*(1-t)*dist a b^2 + dist (CATZero.segment h a b t) c^2 ∧
      test (lengths (D.normSq a) (D.normSq b) (D.normSq c) (p^2) (q^2) (dist a b^2))
        (2 - (p + q + dist a b)) := by
  let o := CATZero.segment h a b t
  let T := TangentCone.coneData h o
  let A := TangentCone.log h o a
  let B := TangentCone.log h o b
  let C := TangentCone.log h o c
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.le, hu.le⟩
  have hab : dist A B = dist a b := by
    have he := TangentCone.log_dist_on_segment h a b ht' (s := 0) (u := 1)
      (by norm_num) (by norm_num)
    rw [(CATZero.segment_spec h a b).1, (CATZero.segment_spec h a b).2.1] at he
    exact he
  have ha : T.normSq A = (t * dist A B) ^ 2 := by
    rw [hab, TangentCone.normSq_log, dist_comm o a, CATZero.segment_left h a b ht']
  have hb : T.normSq B = ((1-t) * dist A B) ^ 2 := by
    rw [hab, TangentCone.normSq_log, CATZero.segment_right h a b ht']
  have hc : (1 - t) * T.pairing A C + t * T.pairing B C = 0 := by
    have h₀ := chord_variation h a b c ht' (s := 0) (by norm_num) hd
    have h₁ := chord_variation h a b c ht' (s := 1) (by norm_num) hd
    rw [(CATZero.segment_spec h a b).1] at h₀
    rw [(CATZero.segment_spec h a b).2.1] at h₁
    rw [TangentCone.pairing_log, TangentCone.pairing_log, h₀, h₁]
    ring
  obtain ⟨Q, hQ⟩ := cone_price4 P h o
  obtain ⟨z, hop, hp⟩ := radial_axis h D o
  have he := tangent_bounds fan Q (TangentCone.catZero h o) T (TangentCone.log h o D.vertex)
    z A B C ht hu hop (hp a).1 (hp b).1 (hp c).1 ((hQ D.vertex a b c).trans hprice) ha hb hc
  unfold data A B C at he
  rw [(hp a).2, (hp b).2, (hp c).2, TangentCone.normSq_log] at he
  unfold A B at hab
  rw [hab] at he
  exact ⟨dist B C, dist C A, dist_nonneg, TangentCone.dist_log_le h o b c, dist_nonneg,
    TangentCone.dist_log_le h o c a, he⟩

theorem strong (fan : Fan) : Strong := by
  intro X inst P h T a b c t ht hu hprice
  let f := fun u => dist (CATZero.segment h a b u) c
  have hlip : LipschitzOnWith (dist a b).toNNReal f (Ioo (0 : ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ dist_nonneg]
    refine (abs_dist_sub_le (CATZero.segment h a b u) (CATZero.segment h a b v) c).trans ?_
    rw [(CATZero.segment_spec h a b).2.2 u ⟨hu.1.le, hu.2.le⟩ v ⟨hv.1.le, hv.2.le⟩, mul_comm]
  have hdense := Measure.dense_of_ae (hlip.ae_differentiableWithinAt_of_mem (μ := volume))
  have hmem : t ∈ Ioo (0 : ℝ) 1 := ⟨ht, hu⟩
  have hcont : ContinuousAt f t := hlip.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hmem)
  have hclosed := strong_closed (dist b c) (dist c a) (dist a b) (T.normSq a) (T.normSq b) (T.normSq c)
  refine hclosed.mem_of_frequently_of_tendsto ?_ (tendsto_id.prodMk_nhds hcont.tendsto)
  have hfreq := mem_closure_iff_frequently.mp (hdense t)
  refine (hfreq.and_eventually (isOpen_Ioo.eventually_mem hmem)).mono ?_
  rintro u ⟨hd, hu⟩
  have hdiff := (hd hu).differentiableAt (isOpen_Ioo.mem_nhds hu)
  exact strong_regular fan P h T a b c hu.1 hu.2 hprice (hdiff.pow 2).hasDerivAt

end Boost.Chord

