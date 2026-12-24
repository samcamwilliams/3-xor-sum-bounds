/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.SupportLower
import Mathlib.Analysis.Convex.Cone.Extension

noncomputable section
open scoped Classical RealInnerProductSpace
namespace Boost.Chord.Pricing
open OAI.LinearAlgebra.SpectralBooks

variable {X : Type} [MetricSpace X] (P : SpectralPlacementPrices ℚ X) (D : Chart X)

def cone : PointedCone ℝ (Test × ℝ) where
  carrier := {p | ∃ z r, Zone D z r ∧ Upper P D (z - p.1) (r + p.2)}
  zero_mem' := by
    refine ⟨0,0,Zone.zero,?_⟩
    simpa using upper_zero P D
  add_mem' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨h,r,hz,hu⟩ ⟨k,u,kz,ku⟩
    refine ⟨h+k,r+u,hz.add kz,?_⟩
    change Upper P D ((h+k)-(a+c)) ((r+u)+(b+d))
    rw [show (h+k)-(a+c) = (h-a)+(k-c) by abel,add_add_add_comm r u b d]
    exact hu.add ku
  smul_mem' := by
    rintro ⟨s,hs⟩ ⟨a,b⟩ ⟨h,r,hz,hu⟩
    refine ⟨s • h,s*r,hz.smul hs,?_⟩
    change Upper P D (s • h - s • a) (s*r+s*b)
    rw [← smul_sub,← mul_add]
    exact hu.smul hs

theorem functional : ∃ L : Test →ₗ[ℝ] ℝ, Monotone L ∧
    (∀ h r, Upper P D h r → L h ≤ r) ∧ (∀ h r, Zone D h r → r ≤ L h) := by
  let F := (LinearMap.snd ℝ Test ℝ).toPMap (LinearMap.fst ℝ Test ℝ).ker
  have pos : ∀ x : F.domain, (x : Test × ℝ) ∈ cone P D → 0 ≤ F x := by
    rintro ⟨⟨a,b⟩,ha⟩ ⟨h,r,hz,hu⟩
    change a = 0 at ha
    change Upper P D (h - a) (r + b) at hu
    rw [ha,sub_zero] at hu
    change 0 ≤ b
    linarith [consistent hz hu]
  have dense : ∀ p : Test × ℝ, ∃ x : F.domain, (x : Test × ℝ) + p ∈ cone P D := by
    rintro ⟨a,b⟩
    obtain ⟨r,hr⟩ := upper_exists P D (-a)
    refine ⟨⟨(0,r-b),rfl⟩,0,0,Zone.zero,?_⟩
    change Upper P D (0 - (0+a)) (0 + (r-b+b))
    simpa using hr
  obtain ⟨g,ge,gp⟩ := riesz_extension (cone P D) F pos dense
  let L := g.comp (LinearMap.inl ℝ Test ℝ)
  have eq (a : Test) (b : ℝ) : g (a,b) = L a + b := by
    have gb : g (0,b) = b := ge ⟨(0,b),rfl⟩
    calc
      _ = g ((a,0) + (0,b)) := by simp
      _ = L a + b := by rw [map_add,gb]; rfl
  have bound (a : Test) (b : ℝ) (ha : (a,b) ∈ cone P D) : 0 ≤ L a + b :=
    (eq a b) ▸ gp _ ha
  refine ⟨L,?_,?_,?_⟩
  · intro a b hab
    have hb := bound (b-a) 0 ⟨0,0,Zone.zero,by
      change Upper P D (0-(b-a)) (0+0)
      rw [add_zero]
      exact (upper_zero P D).mono (sub_nonpos.mpr (sub_nonneg.mpr hab))⟩
    simpa [map_sub] using hb
  · intro h r H
    have hb := bound (-h) r ⟨0,0,Zone.zero,by
      change Upper P D (0- -h) (0+r); simpa using H⟩
    rw [map_neg] at hb
    linarith
  intro h r H
  have hb := bound h (-r) ⟨h,r,H,by
    change Upper P D (h-h) (r + -r); simpa using upper_zero P D⟩
  linarith

end Boost.Chord.Pricing
