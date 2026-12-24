/- Modified from openai/math for Lean 4.33.1 and this proof. -/
import Submission.OAI.Geometry.HyperbolicGroups.TangentRay
namespace OAI
noncomputable section
open Filter Topology
namespace HyperbolicObstruction
namespace MetricLimit
universe u
variable (U : Ultrafilter ℕ) (X : ℕ → Type u) [∀ n, MetricSpace (X n)] (o : ∀ n, X n)

/-- Uniformly bounded pointed sections of the actual varying action spaces. -/
@[ext] structure Bounded (U : Ultrafilter ℕ) (X : ℕ → Type u)
    [∀ n, MetricSpace (X n)] (o : ∀ n, X n) where
  val : ∀ n, X n
  bound : ∃ R : ℝ, ∀ n, dist (o n) (val n) ≤ R

variable {U X o}

lemma bounded_dist (x y : Bounded U X o) :
    ∃ R : ℝ, ∀ n, dist (x.val n) (y.val n) ∈ Set.Icc 0 R := by
  obtain ⟨R, hR⟩ := x.bound
  obtain ⟨S, hS⟩ := y.bound
  exact ⟨R + S, fun n => ⟨dist_nonneg, (dist_triangle (x.val n) (o n) (y.val n)).trans
    (by rw [dist_comm (x.val n)]; exact add_le_add (hR n) (hS n))⟩⟩

/-- Real ultrafilter distance; boundedness proves convergence rather than
assuming existence of a limiting metric. -/
def preDist (x y : Bounded U X o) : ℝ :=
  limUnder (U : Filter ℕ) (fun n => dist (x.val n) (y.val n))

lemma tendsto_dist (x y : Bounded U X o) :
    Tendsto (fun n => dist (x.val n) (y.val n)) (U : Filter ℕ) (𝓝 (preDist x y)) := by
  obtain ⟨R, hR⟩ := bounded_dist x y
  have hh := isCompact_Icc.ultrafilter_le_nhds' (U.map (fun n => dist (x.val n) (y.val n)))
    (show Set.Icc (0 : ℝ) R ∈ U.map (fun n => dist (x.val n) (y.val n)) from
      by
        change ∀ᶠ n in (U : Filter ℕ), dist (x.val n) (y.val n) ∈ Set.Icc (0 : ℝ) R
        exact Filter.Eventually.of_forall hR)
  obtain ⟨a, ha, ht⟩ := hh
  exact tendsto_nhds_limUnder ⟨a, ht⟩

instance : PseudoMetricSpace (Bounded U X o) where
  dist := preDist
  dist_self x := by
    exact tendsto_nhds_unique (tendsto_dist x x) (by simpa only [dist_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) U (𝓝 0)))
  dist_comm x y := by simp only [preDist, dist_comm]
  dist_triangle x y z := le_of_tendsto_of_tendsto (tendsto_dist x z)
    ((tendsto_dist x y).add (tendsto_dist y z))
    (Filter.Eventually.of_forall fun n => dist_triangle (x.val n) (y.val n) (z.val n))

/-- The separated metric ultralimit. Completeness is not needed for the finite
obstruction; all segment and CN comparisons are established below. -/
abbrev Space := SeparationQuotient (Bounded U X o)

def point (x : Bounded U X o) : Space (U := U) (X := X) (o := o) := SeparationQuotient.mk x

lemma tendsto_point_dist (x y : Bounded U X o) :
    Tendsto (fun n => dist (x.val n) (y.val n)) U (𝓝 (dist (point x) (point y))) :=
  tendsto_dist x y

variable (h : ∀ n, CATZero (X n))

/-- Coordinate segments are clamped outside the parameter interval, so the
boundedness obligation never relies on the arbitrary extension of a segment. -/
def segment (x y : Bounded U X o) (t : ℝ) : Bounded U X o :=
  if ht : t ∈ Set.Icc (0 : ℝ) 1 then
    ⟨fun n => CATZero.segment (h n) (x.val n) (y.val n) t, by
      obtain ⟨R, hR⟩ := x.bound
      obtain ⟨S, hS⟩ := y.bound
      refine ⟨2 * R + S, fun n => ?_⟩
      have hd : dist (x.val n) (y.val n) ≤ R + S :=
        (dist_triangle (x.val n) (o n) (y.val n)).trans (by
          rw [dist_comm (x.val n)]; exact add_le_add (hR n) (hS n))
      calc
        _ ≤ dist (o n) (x.val n) + dist (x.val n)
          (CATZero.segment (h n) (x.val n) (y.val n) t) := dist_triangle _ _ _
        _ = dist (o n) (x.val n) + t * dist (x.val n) (y.val n) := by
          rw [CATZero.segment_left (h n) _ _ ht]
        _ ≤ R + dist (x.val n) (y.val n) := add_le_add (hR n)
          (mul_le_of_le_one_left dist_nonneg ht.2)
        _ ≤ 2 * R + S := by linarith⟩
  else x

lemma segment_val (x y : Bounded U X o) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (segment h x y t).val n = CATZero.segment (h n) (x.val n) (y.val n) t := by
  simp only [segment, dif_pos ht]

lemma segment_zero (x y : Bounded U X o) : segment h x y 0 = x := by
  apply Bounded.ext
  funext n
  rw [segment_val h x y (by norm_num)]
  exact (CATZero.segment_spec (h n) _ _).1

lemma segment_one (x y : Bounded U X o) : segment h x y 1 = y := by
  apply Bounded.ext
  funext n
  rw [segment_val h x y (by norm_num)]
  exact (CATZero.segment_spec (h n) _ _).2.1

lemma segment_dist (x y : Bounded U X o) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (point (segment h x y s)) (point (segment h x y t)) =
      |s - t| * dist (point x) (point y) := by
  apply tendsto_nhds_unique (tendsto_point_dist _ _)
  convert (tendsto_point_dist x y).const_mul |s - t| using 1
  funext n
  rw [segment_val h x y hs, segment_val h x y ht, CATZero.segment_dist (h n) _ _ hs ht]

lemma segment_cn (x y z : Bounded U X o) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (point z) (point (segment h x y t)) ^ 2 ≤
      (1 - t) * dist (point z) (point x) ^ 2 + t * dist (point z) (point y) ^ 2 -
        t * (1 - t) * dist (point x) (point y) ^ 2 := by
  apply le_of_tendsto_of_tendsto ((tendsto_point_dist z (segment h x y t)).pow 2)
    ((((tendsto_point_dist z x).pow 2).const_mul (1 - t)).add
      (((tendsto_point_dist z y).pow 2).const_mul t) |>.sub
        (((tendsto_point_dist x y).pow 2).const_mul (t * (1 - t))))
  apply Filter.Eventually.of_forall
  intro n
  dsimp only
  rw [segment_val h x y ht]
  exact CATZero.segment_cn (h n) _ _ _ ht

include h

/-- CAT(0) comparison survives this metric ultralimit, proved directly from CN
and the convergence of every bounded pair of coordinate sections. -/
theorem catZero : CATZero (Space (U := U) (X := X) (o := o)) := by
  intro x y
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
  refine ⟨fun t => point (segment h x y t), ⟨?_, ?_, ?_⟩, ?_⟩
  · dsimp only
    rw [segment_zero]
    rfl
  · dsimp only
    rw [segment_one]
    rfl
  · exact fun s hs t ht => segment_dist h x y hs ht
  · intro z t ht
    obtain ⟨z, rfl⟩ := SeparationQuotient.surjective_mk z
    exact segment_cn h x y z ht

/-- Uniqueness identifies actual chosen limit segments, not just their endpoints. -/
lemma point_segment (x y : Bounded U X o) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    point (segment h x y t) = CATZero.segment (catZero h) (point x) (point y) t := by
  apply CATZero.eq_segment_of_dist (catZero h) ht
  · have he := segment_dist h x y (s := 0) (by norm_num) ht
    rw [segment_zero, zero_sub, abs_neg, abs_of_nonneg ht.1] at he
    exact he
  · have he := segment_dist h x y ht (t := 1) (by norm_num)
    rw [segment_one, abs_of_nonpos (sub_nonpos.mpr ht.2)] at he
    simpa only [neg_sub] using he

end MetricLimit
end HyperbolicObstruction
end
noncomputable section
namespace HyperbolicObstruction
open Filter Topology

/-- A one-sided error estimate suffices; the action-dependent errors need not
converge, and no illicit interchange of angle and ultralimit is used. -/
theorem le_of_tendsto_upper_error {α : Type*} {l : Filter α} [l.NeBot]
    {f g e : α → ℝ} {a b : ℝ} (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, e n < ε)
    (hfg : ∀ᶠ n in l, f n ≤ g n + e n) : a ≤ b := by
  by_contra hab
  have hab' : b < a := lt_of_not_ge hab
  have hε : 0 < (a - b) / 2 := by linarith
  have hb : a ≤ b + (a - b) / 2 :=
    le_of_tendsto_of_tendsto hf (hg.add_const ((a - b) / 2)) (by
      filter_upwards [he _ hε, hfg] with n hn hfn
      exact hfn.trans (add_le_add_right hn.le _))
  linarith

namespace MetricLimit
universe u
variable {U : Ultrafilter ℕ} {X : ℕ → Type u} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}

lemma tendsto_point_dist_sq (x y : Bounded U X o) :
    Tendsto (fun n => dist (x.val n) (y.val n) ^ 2) U (𝓝 (dist (point x) (point y) ^ 2)) :=
  (tendsto_point_dist x y).pow 2

lemma dist_sq_eq_of_tendsto (hU : (U : Filter ℕ) ≤ atTop) (x y : Bounded U X o)
    {a : ℝ} (ha : Tendsto (fun n => dist (x.val n) (y.val n) ^ 2) atTop (𝓝 a)) :
    dist (point x) (point y) ^ 2 = a :=
  tendsto_nhds_unique (tendsto_point_dist_sq x y) (ha.mono_left hU)

lemma lower_of_eventually (hU : (U : Filter ℕ) ≤ atTop) (x y : Bounded U X o) {a : ℝ}
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, a - ε ≤ dist (x.val n) (y.val n) ^ 2) :
    a ≤ dist (point x) (point y) ^ 2 := by
  by_contra hn
  have he : 0 < (a - dist (point x) (point y) ^ 2) / 2 := by linarith
  have hh := le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_point_dist_sq x y) (hU (ha _ he))
  linarith

end MetricLimit
end HyperbolicObstruction
end
end OAI

namespace OAI
namespace HyperbolicObstruction
namespace MetricScale
universe u
@[ext] structure Space (r : ℝ) (hr : 0 < r) (X : Type u) where
  val : X

variable {r : ℝ} {hr : 0 < r} {X : Type u} [MetricSpace X]

instance : MetricSpace (Space r hr X) where
  dist x y := r * dist x.val y.val
  dist_self x := by simp
  dist_comm x y := by simp only [dist_comm]
  dist_triangle x y z := by
    simpa only [mul_add] using mul_le_mul_of_nonneg_left
      (dist_triangle x.val y.val z.val) hr.le
  eq_of_dist_eq_zero {x y} h := by
    apply Space.ext
    exact dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hr.ne')

lemma dist_eq (x y : Space r hr X) : dist x y = r * dist x.val y.val := rfl

variable (h : CATZero X)
include h

theorem catZero : CATZero (Space r hr X) := by
  intro x y
  refine ⟨fun t => ⟨CATZero.segment h x.val y.val t⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · apply Space.ext
    exact (CATZero.segment_spec h _ _).1
  · apply Space.ext
    exact (CATZero.segment_spec h _ _).2.1
  · intro s hs t ht
    change r * dist (CATZero.segment h x.val y.val s) (CATZero.segment h x.val y.val t) =
      |s - t| * (r * dist x.val y.val)
    rw [CATZero.segment_dist h _ _ hs ht]
    ring
  · intro z t ht
    have hi := mul_le_mul_of_nonneg_left (CATZero.segment_cn h x.val y.val z.val ht)
      (sq_nonneg r)
    simp only [dist_eq]
    nlinarith only [hi]

lemma val_segment (x y : Space r hr X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (CATZero.segment (catZero h) x y t).val = CATZero.segment h x.val y.val t := by
  let z : Space r hr X := ⟨CATZero.segment h x.val y.val t⟩
  have he : z = CATZero.segment (catZero h) x y t := by
    apply CATZero.eq_segment_of_dist (catZero h) ht
    · change r * dist x.val (CATZero.segment h x.val y.val t) = t * (r * dist x.val y.val)
      rw [CATZero.segment_left h _ _ ht]
      ring
    · change r * dist (CATZero.segment h x.val y.val t) y.val = (1 - t) * (r * dist x.val y.val)
      rw [CATZero.segment_right h _ _ ht]
      ring
  exact congrArg Space.val he.symm

end MetricScale


end HyperbolicObstruction
end OAI
