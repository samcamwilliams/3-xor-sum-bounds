/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Curve.Stack

noncomputable section
open scoped Classical
namespace Boost.Curve
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
namespace Plane

variable {X : Type} [MetricSpace X] (P : SpectralPlacementPrices ℚ X) (D : Chart X)

private theorem same_len {a b u v : Pt} (ha : 0 ≤ a.2) (hb : 0 ≤ b.2) (hu : 0 ≤ u.2)
    (hv : 0 ≤ v.2) (he : a - b = u - v) : dist (D.f a) (D.f b) = dist (D.f u) (D.f v) := by
  simpa using same D ha hb hu hv (show (0:ℝ) ≤ 1 by norm_num) (by simpa using he)

set_option maxHeartbeats 1600000 in
theorem triangle (u v w : Pt) (hu : u.2 = 0) (hv : v.2 = 0) (hw : 0 ≤ w.2) :
    dist (D.f u) (D.f w) + dist (D.f v) (D.f w) + dist (D.f u) (D.f v) ≤
      2 * P.diagonal {D.f u,D.f v,D.f w} := by
  let half := fun a : Pt => (1/2:ℝ) • a
  let x := half (u-v)
  let y := half (w-u)
  let z := half (w-v)
  have h0 : 0 ≤ (0:Pt).2 := le_rfl
  have hx : 0 ≤ x.2 := by simp [x,half,hu,hv]
  have hy : 0 ≤ y.2 := by simp [y,half,hu]; positivity
  have hz : 0 ≤ z.2 := by simp [z,half,hv]; positivity
  let S := fun _ : Unit => half v
  let I := Bool × Bool × Bool × Unit
  let C : I → Pt := edge (edge (edge S x) y) z
  have base : stack P D S 0 := by
    refine ⟨fun _ => by simp [S,half,hv], fun _ _ => P.diagonal_nonneg _⟩
  have hc := push P D (push P D (push P D base x hx) y hy) z hz
  have lower : (dist (D.f u) (D.f w) + dist (D.f v) (D.f w) + dist (D.f u) (D.f v))/2 ≤
      cost P D C := by
    have h := hc.2 0 h0
    rw [show (fun i => edge (edge (edge S x) y) z i + 0) = C from funext fun _ => add_zero _,
      same D hx h0 hu.ge hv.ge (show (0:ℝ) ≤ 1/2 by norm_num) (sub_zero _),
      same D hy h0 hw hu.ge (show (0:ℝ) ≤ 1/2 by norm_num) (sub_zero _),
      same D hz h0 hw hv.ge (show (0:ℝ) ≤ 1/2 by norm_num) (sub_zero _),
      dist_comm (D.f w) (D.f u),dist_comm (D.f w) (D.f v)] at h
    linarith
  have represent (i : I) : ∃ a ∈ ({u,v,w} : Finset Pt), ∃ b ∈ ({w-u,w-v,0} : Finset Pt),
      C i - a = (1/2 : ℝ) • (b-a) := by
    rcases i with ⟨_|_,_|_,_|_,_⟩
    · exact ⟨v,by simp,0,by simp,by simp [C,edge,S,half]; module⟩
    · exact ⟨u,by simp,0,by simp,by simp [C,edge,S,half,x]; module⟩
    · exact ⟨v,by simp,w-u,by simp,by simp [C,edge,S,half,y]; module⟩
    · exact ⟨w,by simp,0,by simp,by simp [C,edge,S,half,x,y]; module⟩
    · exact ⟨w,by simp,0,by simp,by simp [C,edge,S,half,z]; module⟩
    · exact ⟨u,by simp,w-v,by simp,by simp [C,edge,S,half,x,z]; module⟩
    · exact ⟨w,by simp,w-u,by simp,by simp [C,edge,S,half,y,z]; module⟩
    · exact ⟨w,by simp,w-v,by simp,by simp [C,edge,S,half,x,y,z]; module⟩
  choose A ha B hb hab using represent
  have hwu : 0 ≤ (w-u).2 := by simpa [hu] using hw
  have hwv : 0 ≤ (w-v).2 := by simpa [hv] using hw
  have ap (i) : 0 ≤ (A i).2 := by
    have r := ha i; simp only [Finset.mem_insert,Finset.mem_singleton] at r
    rcases r with r|r|r <;> rw [r] <;> first | exact hu.ge | exact hv.ge | exact hw
  have bp (i) : 0 ≤ (B i).2 := by
    have r := hb i; simp only [Finset.mem_insert,Finset.mem_singleton] at r
    rcases r with r|r|r <;> rw [r] <;> assumption
  have upper := blend P D (by norm_num : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1) ap bp hab
  have a1 : cost P D A ≤ P.diagonal {D.f u,D.f v,D.f w} := by
    apply P.diagonal_mono
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    simpa using Finset.mem_image_of_mem D.f (ha i)
  have b1 : cost P D B ≤ P.diagonal {D.f (w-u),D.f (w-v),D.f 0} := by
    apply P.diagonal_mono
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    simpa using Finset.mem_image_of_mem D.f (hb i)
  have tri := P.diagonal_triangle_le_half_perimeter (D.f (w-u)) (D.f (w-v)) (D.f 0)
  rw [same_len D hwu hwv hv.ge hu.ge (by abel),same_len D hwv h0 hw hv.ge (by abel),
    same_len D h0 hwu hu.ge hw (by abel),dist_comm (D.f v) (D.f u),dist_comm (D.f w) (D.f v)] at tri
  linarith

end Plane

theorem flat : Flat := by
  intro X _ P h T c d x ho hx s t hs ht
  let D := Plane.fromCone h T ho hx
  have e₁ : D.f (s,0) = T.scale s c := by
    simp [D,Plane.fromCone,Plane.lay,hs,ConeData.translate,T.scale_zero,T.add_comm h T.vertex,T.add_vertex]
  have e₂ : D.f (-t,0) = T.scale t d := by
    rcases ht.eq_or_lt with ht|ht
    · subst t; simp [D,Plane.fromCone,Plane.lay,ConeData.translate,T.scale_zero,T.add_vertex]
    simp [D,Plane.fromCone,Plane.lay,ht.not_ge,ConeData.translate,T.scale_zero,T.add_comm h T.vertex,T.add_vertex]
  have e₃ : D.f (0,1) = x := by
    simp [D,Plane.fromCone,Plane.lay,ConeData.translate,T.scale_zero,T.scale_one,T.add_vertex]
  simpa only [e₁,e₂,e₃] using Plane.triangle P D (s,0) (-t,0) (0,1) rfl rfl zero_le_one

end Boost.Curve
