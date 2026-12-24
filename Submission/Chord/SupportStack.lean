/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Base
import Submission.Curve.Flat

noncomputable section
open scoped Classical RealInnerProductSpace
namespace Boost.Chord.Pricing
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

structure Chart (X : Type) [MetricSpace X] where
  f : E → X
  n : E
  iso : ∀ u v, 0 ≤ ⟪n,u⟫ → 0 ≤ ⟪n,v⟫ → dist (f u) (f v) = dist u v

variable {X : Type} [MetricSpace X] (P : SpectralPlacementPrices ℚ X)
  (D : Chart X) {I : Type} [Fintype I] [Nonempty I]

def ok (x : E) := 0 ≤ ⟪D.n,x⟫

theorem origin : ok D 0 := by simp [ok]

theorem plus {x y : E} (hx : ok D x) (hy : ok D y) : ok D (x+y) := by
  unfold ok; rw [inner_add_right]; exact add_nonneg hx hy

theorem scale {x : E} {r : ℝ} (hr : 0 ≤ r) (hx : ok D x) : ok D (r • x) := by
  unfold ok; rw [real_inner_smul_right]; exact mul_nonneg hr hx

theorem same {p q r s : E} (hp : ok D p) (hq : ok D q) (hr : ok D r) (hs : ok D s)
    {t : ℝ} (ht : 0 ≤ t) (he : p - q = t • (r - s)) :
    dist (D.f p) (D.f q) = t * dist (D.f r) (D.f s) := by
  rw [D.iso p q hp hq,D.iso r s hr hs,dist_eq_norm,dist_eq_norm,he,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg ht]

def cost (S : I → E) := P.diagonal (Finset.univ.image (D.f ∘ S))

theorem blend {A B C : I → E} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ i, ok D (A i)) (hb : ∀ i, ok D (B i))
    (hc : ∀ i, C i - A i = t • (B i - A i)) :
    cost P D C ≤ (1-t) * cost P D A + t * cost P D B := by
  let bot := fun _ : I => false
  let top := fun _ : I => true
  let μ := fun v : I → Bool => (if v = bot then 1-t else 0) + if v = top then t else 0
  have hμ : ∀ v, 0 ≤ μ v := by
    intro v
    unfold μ
    split_ifs <;> linarith [ht.1,ht.2]
  have hm : ∑ v, μ v = 1 := by simp [μ, Finset.sum_add_distrib]
  have hh : ∀ i, (∑ v : I → Bool, if v i then μ v else 0) = t := by
    intro i
    rw [Finset.sum_eq_single top]
    · have ne : top ≠ bot := by intro e; simpa [top,bot] using congrFun e i
      simp [μ, ne, show top i = true from rfl]
    · intro v _ hv
      by_cases e : v = bot
      · subst v; simp [bot]
      simp [μ,hv,e]
    · simp
  have pos (i : I) : ok D (C i) := by
    rw [show C i = (1-t) • A i + t • B i by
      rw [← sub_add_cancel (C i) (A i),hc]; module]
    exact plus D (scale D (sub_nonneg.mpr ht.2) (ha i)) (scale D ht.1 (hb i))
  have H := P.joint_convexity (SiteTensor.Raw.diagonal I ℚ (Fin 2))
    (D.f ∘ A) (D.f ∘ C) (D.f ∘ B) (fun _ => t) (fun _ => ht)
    (fun i => (same D (pos i) (ha i) (hb i) (ha i) ht.1 (hc i)).trans
      (congrArg (t * ·) (dist_comm _ _)))
    (fun i => same D (pos i) (hb i) (ha i) (hb i) (sub_nonneg.mpr ht.2)
      (by rw [← sub_add_sub_cancel (C i) (A i) (B i),hc]; module)) μ hμ hm hh
  simpa [μ,add_mul,ite_mul, Finset.sum_add_distrib, top,bot, P.price_binaryDiagonal_eq, cost,
    Function.comp_def] using H

theorem slide (S : I → E) (hs : ∀ i, ok D (S i)) (v : E) (hv : ok D v) :
    cost P D (fun i => S i + v) ≤ cost P D S := by
  let F (r : ℝ) (i : I) := S i + r • v
  have p {r : ℝ} (hr : 0 ≤ r) (i) : ok D (F r i) := plus D (hs i) (scale D hr hv)
  let j : I := Classical.arbitrary I
  let B := ∑ i, dist (D.f (S i)) (D.f (S j))
  have upper (r : ℝ) (hr : 0 ≤ r) : cost P D (F r) ≤ B := by
    have h := P.diagonal_transport (D.f ∘ F r) (fun _ : I => D.f (F r j))
    have he (i : I) : dist (D.f (F r i)) (D.f (F r j)) = dist (D.f (S i)) (D.f (S j)) := by
      simpa using same D (p hr i) (p hr j) (hs i) (hs j) (show (0:ℝ) ≤ 1 by norm_num)
        (by simp [F])
    rw [show Finset.univ.image (fun _ : I => D.f (F r j)) = {D.f (F r j)} by ext; simp [eq_comm],
      P.diagonal_singleton,
      Real.dist_eq, sub_zero] at h
    apply (le_abs_self _).trans
    simpa only [Function.comp_apply,he,B,cost] using h
  by_contra! h
  let L := cost P D (fun i => S i + v)
  have hl : 0 < L - cost P D S := sub_pos.mpr h
  let r := 1 + |B - cost P D S| / (L - cost P D S)
  have hr : 1 ≤ r := le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hl.le)
  have hp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hn : B - cost P D S < r * (L - cost P D S) := by
    unfold r
    rw [add_mul,one_mul, div_mul_cancel₀ _ hl.ne']
    linarith [le_abs_self (B - cost P D S)]
  have m : L ≤ (1 - r⁻¹) * cost P D S + r⁻¹ * cost P D (F r) :=
    blend P D ⟨by positivity, inv_le_one_of_one_le₀ hr⟩ hs (p hp.le)
      (fun i => by simp [F,smul_smul,hp.ne'])
  have n := mul_le_mul_of_nonneg_left m hp.le
  rw [mul_add,← mul_assoc, mul_sub, mul_one, mul_inv_cancel₀ hp.ne',← mul_assoc,
    mul_inv_cancel₀ hp.ne'] at n
  linarith [upper r hp.le]

def edge (S : I → E) (v : E) (j : Bool × I) := if j.1 then S j.2 + v else S j.2

def stack (S : I → E) (r : ℝ) :=
  (∀ i, ok D (S i)) ∧ ∀ t : E, ok D t → r ≤ cost P D (fun i => S i + t)

omit [Nonempty I] in
theorem image_edge (S : I → E) (v t : E) :
    Finset.univ.image (D.f ∘ fun j => edge S v j + t) =
      (Finset.univ.image (fun j => D.f (S j + t))) ∪
      (Finset.univ.image (fun j => D.f (S j + (v+t)))) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Prod.exists,
    Bool.exists_bool, Function.comp_apply, edge, Bool.false_eq_true, if_false, if_true, add_assoc]

theorem push {S : I → E} {r : ℝ} (s : stack P D S r) (v : E) (hv : ok D v) :
    stack P D (edge S v) (r + dist (D.f v) (D.f 0)) := by
  have pos (j) : ok D (edge S v j) := by
    unfold edge
    split
    · exact plus D (s.1 j.2) hv
    exact s.1 j.2
  refine ⟨pos,fun t ht => ?_⟩
  let H := cost P D (fun j => edge S v j + t)
  let F (n : ℕ) := Finset.univ.image fun i => D.f (S i + (n • v + t))
  have vpos (n : ℕ) : ok D (n • v) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; exact scale D (Nat.cast_nonneg _) hv
  have fv (n : ℕ) : r ≤ P.diagonal (F n) := s.2 _ (plus D (vpos n) ht)
  have g (n : ℕ) : P.diagonal (F n ∪ F (n+1)) ≤ H := by
    have h := slide P D (fun j => edge S v j + t) (fun j => plus D (pos j) ht) _ (vpos n)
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
    have ha (k) : ok D (a k) := plus D (s.1 i) (plus D (vpos k) ht)
    have hsub : {D.f (a n),D.f (a 0)} ⊆ F 0 ∪ F n := by
      apply Finset.insert_subset
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    rw [← same D (ha n) (ha 0) hv (origin D) (Nat.cast_nonneg n)
      (by rw [sub_zero, Nat.cast_smul_eq_nsmul]; simp [a]), ← P.diagonal_pair]
    exact P.diagonal_mono hsub
  by_contra! contra
  let d := dist (D.f v) (D.f 0) - (H-r)
  have hd : 0 < d := by unfold d H; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (P.diagonal (F 0) / d)
  have he := (div_lt_iff₀ hd).mp hn
  unfold d at he
  linarith [lower n,upper n]

end Boost.Chord.Pricing
