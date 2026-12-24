/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Curve.Geometry

noncomputable section
namespace Boost.Curve
open OAI.HyperbolicObstruction Filter Topology
open CATZero TangentCone UniformSpace

theorem center : Center := by
  intro X _ _ h a b c l m n hl hm hn one
  letI : Nonempty X := ⟨a⟩
  let f (p : X) := l * dist p a ^ 2 + m * dist p b ^ 2 + n * dist p c ^ 2
  have cont : Continuous f := by unfold f; fun_prop
  have low : BddBelow (Set.range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨p,rfl⟩
    unfold f; positivity
  have conv (x y : X) : f (mid h x y) ≤ (f x + f y) / 2 - dist x y ^ 2 / 4 := by
    have e (p : X) := mid_cn h x y p
    unfold f
    simp_rw [dist_comm (mid h x y),dist_comm x a,dist_comm x b,dist_comm x c,
      dist_comm y a,dist_comm y b,dist_comm y c] <;> skip
    linarith only [mul_le_mul_of_nonneg_left (e a) hl.le,mul_le_mul_of_nonneg_left (e b) hm.le,
      mul_le_mul_of_nonneg_left (e c) hn.le,congrArg (· * dist x y ^ 2) one]
  obtain ⟨o, opt⟩ := strongly_convex_minimum (mid h) f cont low conv
  have direct (z : X) : l * tangentPairing h o z a + m * tangentPairing h o z b +
      n * tangentPairing h o z c ≤ 0 := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
    have hr : Tendsto (fun t : ℝ => t ^ 2 * dist o z ^ 2 / 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((ht.pow 2).mul_const (dist o z ^ 2)).div_const 2
    have e (p) := radialPairing_endpoint_tendsto h o z p
    apply le_of_tendsto_of_tendsto (((e a).const_mul l |>.add ((e b).const_mul m)).add
      ((e c).const_mul n)) hr
    filter_upwards [htp] with t hpos
    have hp := sq_pos_of_pos hpos
    have eq (p : X) : dist (segment h o z (t^2)) p ^ 2 =
        (t^2)^2 * dist o z ^ 2 + dist o p ^ 2 - 2 * t^2 * radialPairing h o z p (t^2) 1 := by
      dsimp [radialPairing]
      rw [(segment_spec h o p).2.1]
      field_simp
      ring
    have H := opt (segment h o z (t^2))
    simp only [f,eq] at H
    apply (mul_le_mul_iff_of_pos_left hp).mp
    linarith only [H,congrArg (· * ((t^2)^2*dist o z^2)) one]
  refine ⟨o,fun v => ?_⟩
  induction v using Completion.induction_on with
  | hp =>
    apply isClosed_le _ continuous_const
    unfold ConeData.pairing ConeData.normSq
    fun_prop
  | ih p =>
    simp_rw [pairing_ray_log]
    linarith only [mul_nonpos_of_nonneg_of_nonpos p.weight.coe_nonneg (direct p.point)]

end Boost.Curve
