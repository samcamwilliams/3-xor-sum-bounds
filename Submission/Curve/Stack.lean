/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Curve.Shift

noncomputable section
open scoped Classical
namespace Boost.Curve.Plane
open OAI.LinearAlgebra.SpectralBooks

variable {X : Type} [MetricSpace X] (P : SpectralPlacementPrices ℚ X)
  (D : Chart X) {I : Type} [Fintype I] [Nonempty I]

def edge (S : I → Pt) (v : Pt) (j : Bool × I) := if j.1 then S j.2 + v else S j.2

def stack (S : I → Pt) (r : ℝ) :=
  (∀ i, 0 ≤ (S i).2) ∧ ∀ t : Pt, 0 ≤ t.2 → r ≤ cost P D (fun i => S i + t)

omit [Nonempty I] in
theorem image_edge (S : I → Pt) (v t : Pt) :
    Finset.univ.image (D.f ∘ fun j => edge S v j + t) =
      (Finset.univ.image (fun j => D.f (S j + t))) ∪
      (Finset.univ.image (fun j => D.f (S j + (v+t)))) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Prod.exists,
    Bool.exists_bool, Function.comp_apply, edge, Bool.false_eq_true, if_false, if_true, add_assoc]

theorem push {S : I → Pt} {r : ℝ} (s : stack P D S r) (v : Pt) (hv : 0 ≤ v.2) :
    stack P D (edge S v) (r + dist (D.f v) (D.f 0)) := by
  have pos (j) : 0 ≤ (edge S v j).2 := by
    unfold edge
    split
    · exact add_nonneg (s.1 j.2) hv
    exact s.1 j.2
  refine ⟨pos,fun t ht => ?_⟩
  let H := cost P D (fun j => edge S v j + t)
  let F (n : ℕ) := Finset.univ.image fun i => D.f (S i + (n • v + t))
  have vpos (n : ℕ) : 0 ≤ (n • v).2 := by simpa using nsmul_nonneg hv n
  have fv (n : ℕ) : r ≤ P.diagonal (F n) := s.2 _ (add_nonneg (vpos n) ht)
  have g (n : ℕ) : P.diagonal (F n ∪ F (n+1)) ≤ H := by
    have h := slide P D (fun j => edge S v j + t) (fun j => add_nonneg (pos j) ht) _ (vpos n)
    have e : (fun i => edge S v i + t + n • v) = (fun i => edge S v i + (n • v + t)) :=
      funext fun i => by abel
    rw [e,cost,image_edge] at h
    simpa only [F,H,cost,add_smul,one_smul,add_assoc,add_left_comm,add_comm] using h
  have upper (n : ℕ) : P.diagonal (F 0 ∪ F n) ≤ P.diagonal (F 0) + n * (H-r) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hI : F n ⊆ (F 0 ∪ F n) ∩ (F n ∪ F (n+1)) := by
        intro x hx
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hx,Finset.mem_union_left _ hx⟩
      have hU : F 0 ∪ F (n+1) ⊆ (F 0 ∪ F n) ∪ (F n ∪ F (n+1)) :=
        Finset.union_subset_union Finset.subset_union_left Finset.subset_union_right
      have ne : (F n).Nonempty := Finset.univ_nonempty.image _
      have hm := P.intersectingSubmodular (ne.mono hI)
      rw [Nat.cast_succ]
      linarith [fv n, P.diagonal_mono hI,P.diagonal_mono hU,g n]
  have lower (n : ℕ) : n * dist (D.f v) (D.f 0) ≤ P.diagonal (F 0 ∪ F n) := by
    let i := Classical.arbitrary I
    let a (k : ℕ) := S i + (k • v + t)
    have ha (k) : 0 ≤ (a k).2 := add_nonneg (s.1 i) (add_nonneg (vpos k) ht)
    have hsub : {D.f (a n),D.f (a 0)} ⊆ F 0 ∪ F n := by
      apply Finset.insert_subset
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    rw [← same D (ha n) (ha 0) hv (show 0 ≤ (0:Pt).2 by exact le_rfl) (Nat.cast_nonneg n)
      (by rw [sub_zero, Nat.cast_smul_eq_nsmul]; simp [a]), ← P.diagonal_pair]
    exact P.diagonal_mono hsub
  by_contra! contra
  let d := dist (D.f v) (D.f 0) - (H-r)
  have hd : 0 < d := by unfold d H; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (P.diagonal (F 0) / d)
  have he := (div_lt_iff₀ hd).mp hn
  unfold d at he
  linarith [lower n,upper n]

end Boost.Curve.Plane
