/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.ExceptSide
import Submission.Offset.CodeDefs

noncomputable section
open scoped Classical
namespace Boost.Offset.Except
open Finset

variable {K H : Type} {L m s : ℕ}

def slice (cap : ℕ) (i j : Mask L) : Mask L :=
  (exists_subset_card_eq (min_le_left (i \ j).card cap)).choose

theorem slice_sub (cap : ℕ) (i j : Mask L) : slice cap i j ⊆ i \ j :=
  (exists_subset_card_eq (min_le_left (i \ j).card cap)).choose_spec.1

theorem slice_card (cap : ℕ) (i j : Mask L) : (slice cap i j).card = min (i \ j).card cap :=
  (exists_subset_card_eq (min_le_left (i \ j).card cap)).choose_spec.2

def cubes (u : Mask L) : Finset (Cube L) := univ.filter (fun v => clip u v = v)

theorem mem_cubes (u : Mask L) (x : Cube L) : x ∈ cubes u ↔ clip u x = x := by
  simp [cubes]

def cubeEquiv (u : Mask L) : (↥u → Bool) ≃ ↥(cubes u) where
  toFun f := ⟨fun i => if hi : i ∈ u then f ⟨i,hi⟩ else false, by
    rw [mem_cubes]; funext i; by_cases h : i ∈ u <;> simp [clip,h]⟩
  invFun v i := v.val i.val
  left_inv f := by funext i; simp [i.property]
  right_inv v := by
    apply Subtype.ext
    have h := (mem_cubes _ _).mp v.property
    refine Eq.trans ?_ h
    funext i; by_cases hi : i ∈ u <;> simp [clip,hi]

theorem cubes_card (u : Mask L) : (cubes u).card = 2 ^ u.card := by
  simpa [Fintype.card_fun] using (Fintype.card_congr (cubeEquiv u)).symm

def qSets (U : Wrd (Mask L) s) := fun t => cubes (U t)

def vSets (K : Type) [Fintype K] (U : Wrd (Mask L) s) :=
  fun t => (univ : Finset K) ×ˢ cubes (U t)ᶜ

abbrev Part {A : Type} (sets : Wrd (Finset A) s) := {v : Wrd A s // ∀ t, v t ∈ sets t}

def merge (q : Cube L) (v : K × Cube L) : K × Cube L := (v.1,fun i => q i || v.2 i)

def low (U : Wrd (Mask L) s) (z : Wrd (K × Cube L) s) : Part (qSets U) :=
  ⟨fun t => clip (U t) (z t).2, by
    intro t; apply (mem_cubes _ _).mpr
    funext i; by_cases h : i ∈ U t <;> simp [clip,h]⟩

def high [Fintype K] (U : Wrd (Mask L) s) (z : Wrd (K × Cube L) s) : Part (vSets K U) :=
  ⟨fun t => ((z t).1,clip (U t)ᶜ (z t).2), by
    intro t
    refine mem_product.mpr ⟨mem_univ _, (mem_cubes _ _).mpr ?_⟩
    funext i; by_cases h : i ∈ U t <;> simp [clip,h]⟩

theorem halves [Fintype K] (U : Wrd (Mask L) s) (z : Wrd (K × Cube L) s) :
    mixed merge (low U z).val (high U z).val = z := by
  funext t; refine Prod.ext rfl ?_
  funext i; by_cases h : i ∈ U t <;> simp [mixed,merge,low,high,clip,h]

def splitEquiv [Fintype K] (U : Wrd (Mask L) s) :
    Wrd (K × Cube L) s ≃ Part (qSets U) × Part (vSets K U) where
  toFun z := (low U z,high U z)
  invFun r := mixed merge r.1.val r.2.val
  left_inv := halves U
  right_inv := by
    rintro ⟨q,v⟩
    have hq (t : Fin s) := (mem_cubes _ _).mp (q.property t)
    have hv (t : Fin s) := (mem_cubes _ _).mp (mem_product.mp (v.property t)).2
    apply Prod.ext
    · apply Subtype.ext; funext t i
      have h1 := congrFun (hq t) i
      have h2 := congrFun (hv t) i
      by_cases h : i ∈ U t <;> simp [low,mixed,merge,clip,h] at h1 h2 ⊢ <;> simp_all
    · apply Subtype.ext; funext t; refine Prod.ext rfl ?_; funext i
      have h1 := congrFun (hq t) i
      have h2 := congrFun (hv t) i
      by_cases h : i ∈ U t <;> simp [high,mixed,merge,clip,h] at h1 h2 ⊢ <;> simp_all

def sectionMask (cap : ℕ) (P : Plan (K × H) L m s) (i j : Fin m) :=
  fun t => slice cap (P.masks i t) (P.masks j t)

variable [Fintype K] [AddCommGroup K] [AddCommGroup H]
  (cap : ℕ) (w : Fin L → K × H) (P : Plan (K × H) L m s) (a b : Wrd (K × H) s)
  (i j : Fin m) (z : Wrd (K × Cube L) s)

theorem bits_split {G : Type} [AddCommGroup G] (g : Fin L → G) (u : Mask L) (x : Cube L) :
    bits g x = bits g (clip u x) + bits g (clip uᶜ x) := by
  unfold bits; rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t _; by_cases h : t ∈ u <;> simp [clip,h]

theorem left_eq (U : Wrd (Mask L) s) :
    leftAt w a z = leftAt w a (high U z).val - bits w ∘ (low U z).val := by
  funext t
  simp only [leftAt,Pi.sub_apply,Function.comp_apply,chart,high,low]
  rw [bits_split w (U t) (z t).2]; abel

theorem right_eq :
    rightAt w P b j z = rightAt w P b j (high (sectionMask cap P i j) z).val := by
  funext t
  simp only [rightAt, Pi.add_apply, high, wing]
  congr 2
  funext r
  by_cases h : r ∈ sectionMask cap P i j t
  · have hn := (mem_sdiff.mp (slice_sub cap (P.masks i t) (P.masks j t) h)).2
    simp [clip,hn]
  · simp [clip,h]

theorem sum_eq :
    leftAt w a z + rightAt w P b i z = leftAt w a (high (sectionMask cap P i j) z).val +
      rightAt w P b i (high (sectionMask cap P i j) z).val := by
  let U := sectionMask cap P i j
  have hr : rightAt w P b i z = rightAt w P b i (high U z).val + bits w ∘ (low U z).val := by
    funext t
    simp only [rightAt,Pi.add_apply,Function.comp_apply,wing,high,low,add_assoc]
    congr 2
    rw [bits_split w (U t) (clip (P.masks i t) (z t).2),add_comm]
    congr 2
    · funext r; by_cases h : r ∈ U t <;> simp [clip,h]
    · funext r; by_cases h : r ∈ U t
      · have hi := (mem_sdiff.mp (slice_sub cap (P.masks i t) (P.masks j t) h)).1
        simp [clip,h,hi]
      · simp [clip,h]
  rw [hr,left_eq w a z U]
  unfold U; abel

end Boost.Offset.Except
