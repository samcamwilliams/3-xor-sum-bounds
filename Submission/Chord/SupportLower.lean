/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.SupportUpper
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
open scoped Classical RealInnerProductSpace Pointwise
namespace Boost.Chord.Pricing
open OAI.LinearAlgebra.SpectralBooks

def seg (a : E) : Test := ⟨fun x => max 0 ⟪a,(x:E)⟫,by fun_prop⟩

theorem support_mem {K : Set E} (hK : IsCompact K) (cK : Convex ℝ K) {b : E}
    (cov : ∀ x : Sphere, ∃ a ∈ K, ⟪b,(x:E)⟫ ≤ ⟪a,(x:E)⟫) : b ∈ K := by
  by_contra h
  obtain ⟨L,r,hL,hr⟩ := geometric_hahn_banach_closed_point cK hK.isClosed h
  let v := (InnerProductSpace.toDual ℝ E).symm L
  have eq (a : E) : ⟪a,v⟫ = L a := by rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
  have hv : v ≠ 0 := by
    intro h0
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:E))).mpr zero_le_one
    obtain ⟨a,ha,_⟩ := cov ⟨x,hx⟩
    have lt := (hL a ha).trans hr
    simp [← eq,h0] at lt
  have hp := norm_pos_iff.mpr hv
  let x : Sphere := ⟨‖v‖⁻¹ • v,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_cancel₀ hp.ne']⟩
  obtain ⟨a,ha,hax⟩ := cov x
  change ⟪b,‖v‖⁻¹ • v⟫ ≤ ⟪a,‖v‖⁻¹ • v⟫ at hax
  rw [real_inner_smul_right,real_inner_smul_right,eq,eq] at hax
  exact (not_le.mpr ((hL a ha).trans hr)) ((mul_le_mul_iff_right₀ (inv_pos.mpr hp)).mp hax)

variable {X : Type} [MetricSpace X] (P : SpectralPlacementPrices ℚ X) (D : Chart X)

inductive Zone : Test → ℝ → Prop
  | zero : Zone 0 0
  | push {h : Test} {r : ℝ} (a : E) (ha : ok D a) (H : Zone h r) : Zone (h + seg a) (r + ‖a‖)

variable {D} {h k : Test} {r u : ℝ}

theorem Zone.add (H : Zone D h r) (G : Zone D k u) : Zone D (h+k) (r+u) := by
  induction G with
  | zero => simpa using H
  | push a ha _ ih => simpa only [add_assoc] using Zone.push a ha ih

theorem Zone.smul (H : Zone D h r) {s : ℝ} (hs : 0 ≤ s) : Zone D (s • h) (s*r) := by
  induction H with
  | zero => simpa using (Zone.zero (D := D))
  | push a ha _ ih =>
    have eq : seg (s • a) = s • seg a := by
      ext x
      change max 0 ⟪s • a,(x:E)⟫ = s * max 0 ⟪a,(x:E)⟫
      rw [real_inner_smul_left,mul_max_of_nonneg _ _ hs,mul_zero]
    simpa only [eq,smul_add,mul_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs] using
      Zone.push _ (scale D hs ha) ih

theorem Zone.realize (H : Zone D h r) : ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
    (A : I → E), stack P D A r ∧ (∃ i, A i = 0) ∧ (∀ i (x : Sphere), ⟪A i,(x:E)⟫ ≤ h x) := by
  induction H with
  | zero =>
    refine ⟨Unit,inferInstance,inferInstance,fun _ => 0,
      ⟨fun _ => origin D,fun _ _ => P.diagonal_nonneg _⟩,⟨(),rfl⟩,?_⟩
    simp
  | @push h r a ha _ ih =>
    obtain ⟨I,inst,ne,A,hA,⟨i,hi⟩,bd⟩ := ih
    have st := Pricing.push P D hA a ha
    rw [D.iso a 0 ha (origin D),dist_zero_right] at st
    refine ⟨Bool × I,inferInstance,inferInstance,edge A a,st,⟨(false,i),hi⟩,?_⟩
    intro j x
    change ⟪edge A a j,(x:E)⟫ ≤ h x + max 0 ⟪a,(x:E)⟫
    unfold edge
    split
    · rw [inner_add_left]; exact add_le_add (bd _ x) (le_max_right ..)
    exact (bd _ x).trans (le_add_of_nonneg_right (le_max_left ..))

variable {P}

theorem consistent (H : Zone D h r) (G : Upper P D h u) : r ≤ u := by
  obtain ⟨K,hK,cK,hx,s,hs,t,ht⟩ := G
  obtain ⟨I,inst,ne,A,hA,⟨i,hi⟩,bd⟩ := (H.smul hs.le).realize P
  have mem (j : I) : A j ∈ s • K := by
    apply support_mem (hK.smul s) (cK.smul s)
    intro x
    obtain ⟨a,ha,hax⟩ := hx x
    refine ⟨s • a,Set.mem_smul_set.mpr ⟨a,ha,rfl⟩,(bd j x).trans ?_⟩
    rw [real_inner_smul_left]; exact mul_le_mul_of_nonneg_left hax hs.le
  choose B hB e using fun j => Set.mem_smul_set.mp (mem j)
  obtain ⟨pos,upper⟩ := ht I B hB
  simp only [e] at pos upper
  have pt : ok D t := by simpa [hi] using pos i
  exact (mul_le_mul_iff_right₀ hs).mp ((hA.2 t pt).trans upper)

end Boost.Chord.Pricing
