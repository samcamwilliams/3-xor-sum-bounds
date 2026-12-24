/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.SupportStack
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology

noncomputable section
open scoped Classical RealInnerProductSpace Pointwise
namespace Boost.Chord.Pricing
open OAI.LinearAlgebra.SpectralBooks

abbrev Sphere := Metric.sphere (0:E) 1
abbrev Test := C(Sphere, ℝ)

theorem unit (x : Sphere) : ‖(x:E)‖ = 1 := by
  exact (dist_zero_right (x:E)).symm.trans (Metric.mem_sphere.mp x.property)

variable {X : Type} [MetricSpace X] (P : SpectralPlacementPrices ℚ X) (D : Chart X)

def Upper (h : Test) (r : ℝ) : Prop :=
  ∃ K : Set E, IsCompact K ∧ Convex ℝ K ∧ (∀ x : Sphere, ∃ a ∈ K, h x ≤ ⟪a,(x:E)⟫) ∧
  ∃ s : ℝ, 0 < s ∧ ∃ t : E, ∀ (I : Type) [Fintype I] [Nonempty I] (A : I → E),
    (∀ i, A i ∈ K) → (∀ i, ok D (s • A i + t)) ∧ cost P D (fun i => s • A i + t) ≤ s*r

theorem combo {a b : E} (ha : ok D a) (hb : ok D b) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) : ok D (p • a + q • b) :=
  plus D (scale D hp ha) (scale D hq hb)

theorem upper_finite {h : Test} (T : Finset E) (t : E)
    (pos : ∀ a ∈ T, ok D (a+t)) (cov : ∀ x : Sphere, ∃ a ∈ T, h x ≤ ⟪a,(x:E)⟫) :
    Upper P D h (P.diagonal (T.image (fun a => D.f (a+t)))) := by
  let R := P.diagonal (T.image (fun a => D.f (a+t)))
  refine ⟨convexHull ℝ (T : Set E), T.finite_toSet.isCompact_convexHull ℝ,
    convex_convexHull _ _, ?_, 1, one_pos, t, ?_⟩
  · intro x
    obtain ⟨a,ha,hax⟩ := cov x
    exact ⟨a,subset_convexHull ℝ (T : Set E) ha,hax⟩
  intro I _ _ A hA
  let S := {B : I → E | (∀ i, ok D (B i + t)) ∧ cost P D (fun i => B i + t) ≤ R}
  have sub : Set.univ.pi (fun _ : I => (T : Set E)) ⊆ S := by
    intro B hB
    refine ⟨fun i => pos _ (hB i trivial),P.diagonal_mono ?_⟩
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨B i,hB i trivial,rfl⟩
  have cv : Convex ℝ S := by
    intro B hB C hC p q hp hq he
    have eq (i : I) : (p • B + q • C) i + t = p • (B i + t) + q • (C i + t) := by
      simp only [Pi.add_apply,Pi.smul_apply,smul_add]
      rw [add_add_add_comm,← add_smul,he,one_smul]
    refine ⟨fun i => (eq i).symm ▸ combo D (hB.1 i) (hC.1 i) hp hq, ?_⟩
    have ep : 1-q = p := by linarith
    refine (blend P D (A := fun i => B i + t) (B := fun i => C i + t)
      (t := q) ⟨hq,by linarith⟩ hB.1 hC.1 (fun i => ?_)).trans ?_
    · rw [eq,← ep]; module
    rw [ep]
    exact (add_le_add (mul_le_mul_of_nonneg_left hB.2 hp)
      (mul_le_mul_of_nonneg_left hC.2 hq)).trans (by rw [← add_mul,he,one_mul])
  have mem : A ∈ convexHull ℝ (Set.univ.pi fun _ : I => (T : Set E)) :=
    mem_convexHull_pi (fun i _ => hA i)
  simp only [one_smul,one_mul]
  exact convexHull_min sub cv mem

theorem upper_exists (h : Test) : ∃ r, Upper P D h r := by
  let U (a : E) := {x : Sphere | h x < ⟪a,(x:E)⟫}
  have ho (a) : IsOpen (U a) :=
    isOpen_lt h.continuous (continuous_const.inner continuous_subtype_val)
  have hu : Set.univ ⊆ ⋃ a, U a := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨(h x + 1) • (x:E),?_⟩
    change h x < ⟪(h x + 1) • (x:E),(x:E)⟫
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,unit]; linarith
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover U ho hu
  let S := insert (0:E) T
  obtain ⟨v,_,hv⟩ := S.exists_min_image (fun a => ⟪D.n,a⟫) (Finset.insert_nonempty ..)
  refine ⟨_,upper_finite P D S (-v) ?_ ?_⟩
  · intro a ha
    rw [ok,inner_add_right,inner_neg_right]; exact sub_nonneg.mpr (hv a ha)
  intro x
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hT (Set.mem_univ x))
  obtain ⟨hat,hax⟩ := Set.mem_iUnion.mp ha
  exact ⟨a,Finset.mem_insert_of_mem hat,le_of_lt hax⟩

variable {P D} {h k : Test} {r u : ℝ}

theorem Upper.mono (H : Upper P D h r) (hk : k ≤ h) : Upper P D k r := by
  obtain ⟨K,hK,cK,hx,rest⟩ := H
  refine ⟨K,hK,cK,fun x => ?_,rest⟩
  obtain ⟨a,ha,hax⟩ := hx x
  exact ⟨a,ha,le_trans (hk x) hax⟩

theorem upper_zero (P : SpectralPlacementPrices ℚ X) (D : Chart X) : Upper P D 0 0 := by
  have H := upper_finite P D (h := 0) {0} 0 (by simp [origin])
    (fun x => ⟨0,by simp,by simp⟩)
  simpa [P.diagonal_singleton] using H

theorem Upper.add (H : Upper P D h r) (G : Upper P D k u) : Upper P D (h+k) (r+u) := by
  obtain ⟨K,hK,cK,hx,p,hp,t,ht⟩ := H
  obtain ⟨L,hL,cL,hy,q,hq,w,hw⟩ := G
  let z := p/(p+q)
  let s := p*q/(p+q)
  have hz : z ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold z; positivity, (div_le_one (by positivity : 0 < p+q)).mpr (by linarith)⟩
  have ez : (1-z)*p = s := by unfold z s; field_simp; ring
  have ew : z*q = s := by unfold z s; ring
  refine ⟨K+L,hK.add hL,cK.add cL,?_,s,by unfold s; positivity,(1-z) • t + z • w,?_⟩
  · intro x
    obtain ⟨a,ha,hax⟩ := hx x
    obtain ⟨b,hb,hbx⟩ := hy x
    exact ⟨a+b,Set.mem_add.mpr ⟨a,ha,b,hb,rfl⟩,by rw [inner_add_left]; exact add_le_add hax hbx⟩
  intro I _ _ A hA
  choose B hB C hC e using fun i => Set.mem_add.mp (hA i)
  obtain ⟨pb,hb⟩ := ht I B hB
  obtain ⟨pc,hc⟩ := hw I C hC
  have eq (i : I) : s • A i + ((1-z) • t + z • w) =
      (1-z) • (p • B i + t) + z • (q • C i + w) := by
    rw [← e i,smul_add,smul_add,smul_add,smul_smul,smul_smul,ez,ew]; abel
  constructor
  · intro i; rw [eq]; exact combo D (pb i) (pc i) (sub_nonneg.mpr hz.2) hz.1
  refine (blend P D hz pb pc (fun i => ?_)).trans ?_
  · rw [eq]; module
  exact (add_le_add (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hz.2))
    (mul_le_mul_of_nonneg_left hc hz.1)).trans (by rw [← mul_assoc,← mul_assoc,ez,ew,mul_add])

theorem Upper.smul (H : Upper P D h r) {c : ℝ} (hc : 0 ≤ c) :
    Upper P D (c • h) (c*r) := by
  rcases hc.eq_or_lt with h0|hc
  · simpa [← h0] using upper_zero P D
  obtain ⟨K,hK,cK,hx,p,hp,t,ht⟩ := H
  refine ⟨c • K,hK.smul c,cK.smul c,?_,p/c,by positivity,t,?_⟩
  · intro x
    obtain ⟨a,ha,hax⟩ := hx x
    exact ⟨c • a,Set.mem_smul_set.mpr ⟨a,ha,rfl⟩,by
      rw [real_inner_smul_left]; exact mul_le_mul_of_nonneg_left hax hc.le⟩
  intro I _ _ A hA
  choose B hB e using fun i => Set.mem_smul_set.mp (hA i)
  have eq (i : I) : (p/c) • A i = p • B i := by rw [← e i,smul_smul,div_mul_cancel₀ _ hc.ne']
  simp only [eq,← mul_assoc,div_mul_cancel₀ _ hc.ne']
  exact ht I B hB

end Boost.Chord.Pricing
