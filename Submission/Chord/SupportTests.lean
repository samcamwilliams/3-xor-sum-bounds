/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.SupportCone

noncomputable section
open scoped Classical RealInnerProductSpace
namespace Boost.Chord.Pricing
open OAI.LinearAlgebra.SpectralBooks

def triangle (a b : E) : Test := ⟨fun x => tri a b x,by unfold tri; fun_prop⟩

def quad (a b c : E) : Test := ⟨fun x => four a b c x,by unfold four tri; fun_prop⟩

theorem tri_vertex (a b x : E) : ∃ v ∈ ({0,a,b} : Finset E), tri a b x ≤ ⟪v,x⟫ := by
  unfold tri
  rcases max_choice 0 (max ⟪a,x⟫ ⟪b,x⟫) with h|h
  · exact ⟨0,by simp,by rw [h,inner_zero_left]⟩
  rw [h]
  rcases max_choice ⟪a,x⟫ ⟪b,x⟫ with h|h
  · exact ⟨a,by simp,h.le⟩
  exact ⟨b,by simp,h.le⟩

theorem widths (u v : ℝ) : max 0 (max u v) + max 0 (max (-u) (-v)) =
    max 0 u + max 0 (v-u) + max 0 (-v) := by
  grind

theorem reflected (a b : E) : triangle a b + triangle (-a) (-b) =
    seg a + seg (b-a) + seg (-b) := by
  ext x
  simp only [ContinuousMap.add_apply,triangle,seg,ContinuousMap.coe_mk,tri,inner_neg_left,
    inner_sub_left]
  exact widths _ _

variable {X : Type} [MetricSpace X] (P : SpectralPlacementPrices ℚ X) (D : Chart X)

theorem upper_quad (a b c : E) (ha : ok D a) (hb : ok D b) (hc : ok D c) :
    Upper P D (quad a b c) (P.diagonal {D.f 0,D.f a,D.f b,D.f c}) := by
  have pos : ∀ v ∈ ({0,a,b,c} : Finset E), ok D (v+0) := by
    simp [origin,ha,hb,hc]
  have cov (x : Sphere) : ∃ v ∈ ({0,a,b,c} : Finset E), quad a b c x ≤ ⟪v,(x:E)⟫ := by
    change ∃ v ∈ ({0,a,b,c} : Finset E), max (tri a b x) ⟪c,(x:E)⟫ ≤ ⟪v,(x:E)⟫
    rcases max_choice (tri a b x) ⟪c,(x:E)⟫ with h|h
    · obtain ⟨v,hv,hx⟩ := tri_vertex a b x
      refine ⟨v,?_,h.le.trans hx⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv ⊢
      tauto
    exact ⟨c,by simp,h.le⟩
  simpa using upper_finite P D _ _ pos cov

theorem upper_triangle (L : Test →ₗ[ℝ] ℝ) (H : ∀ h r, Upper P D h r → L h ≤ r) (a b : E) :
    L (triangle a b) ≤ (‖a‖+‖b‖+‖a-b‖)/2 := by
  let T : Finset E := {0,a,b}
  obtain ⟨v,_,hv⟩ := T.exists_min_image (fun u => ⟪D.n,u⟫) ⟨0,by simp [T]⟩
  let t := -v
  have pos (u : E) (hu : u ∈ T) : ok D (u+t) := by
    rw [ok,inner_add_right,show t = -v from rfl,inner_neg_right]
    exact sub_nonneg.mpr (hv u hu)
  have hU := upper_finite P D (h := triangle a b) T t pos (fun x => tri_vertex a b x)
  have h0 : ok D t := by simpa using pos 0 (by simp [T])
  have ha := pos a (by simp [T])
  have hb := pos b (by simp [T])
  have bound : L (triangle a b) ≤ P.diagonal {D.f t,D.f (a+t),D.f (b+t)} := by
    simpa [T] using H _ _ hU
  refine bound.trans ((P.diagonal_triangle_le_half_perimeter _ _ _).trans ?_)
  rw [D.iso _ _ h0 ha,D.iso _ _ ha hb,D.iso _ _ hb h0,dist_comm t (a+t),
    dist_eq_norm,dist_eq_norm,dist_eq_norm,add_sub_cancel_right,add_sub_cancel_right,
    add_sub_add_right_eq_sub]
  linarith

theorem lower_segment (L : Test →ₗ[ℝ] ℝ) (H : ∀ h r, Upper P D h r → L h ≤ r)
    (G : ∀ h r, Zone D h r → r ≤ L h) (a : E) : ‖a‖ ≤ L (seg a) := by
  have direct (v : E) (hv : ok D v) : ‖v‖ ≤ L (seg v) := by
    simpa using G _ _ (Zone.push _ hv Zone.zero)
  by_cases ha : ok D a
  · exact direct a ha
  have hn : ok D (-a) := by
    rw [ok,inner_neg_right]; exact neg_nonneg.mpr (le_of_not_ge ha)
  have pos : ∀ v ∈ ({-a} : Finset E), ok D (v+a) := by simp [origin]
  have cov (x : Sphere) : ∃ v ∈ ({-a} : Finset E), (seg (-a) - seg a) x ≤ ⟪v,(x:E)⟫ := by
    refine ⟨-a,by simp,?_⟩
    change max 0 ⟪-a,(x:E)⟫ - max 0 ⟪a,(x:E)⟫ ≤ ⟪-a,(x:E)⟫
    rw [inner_neg_left,max_comm 0,max_neg_zero,max_comm 0,add_sub_cancel_right]
  have le : L (seg (-a)) - L (seg a) ≤ 0 := by
    simpa [P.diagonal_singleton] using H _ _ (upper_finite P D _ _ pos cov)
  simpa using (direct (-a) hn).trans (sub_nonpos.mp le)

theorem tests (L : Test →ₗ[ℝ] ℝ) (H : ∀ h r, Upper P D h r → L h ≤ r)
    (G : ∀ h r, Zone D h r → r ≤ L h) (a b : E) :
    L (triangle a b) = (‖a‖+‖b‖+‖a-b‖)/2 := by
  refine le_antisymm (upper_triangle P D L H a b) ?_
  have neg := upper_triangle P D L H (-a) (-b)
  rw [norm_neg,norm_neg,show -a - -b = -(a-b) by abel,norm_neg] at neg
  have total := congrArg L (reflected a b)
  simp only [map_add] at total
  have lower := lower_segment P D L H G
  have hab := lower (b-a)
  rw [norm_sub_rev] at hab
  have hb := lower (-b)
  rw [norm_neg] at hb
  linarith [lower a]

end Boost.Chord.Pricing
