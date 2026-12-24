/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.List

noncomputable section
open scoped Classical
open Finset
namespace Boost.Joint.ListFlat
open Offset Offset.Join

variable {I : Type} {n a m t s : I → ℕ} {e A : I → Val}
  {X : I → Type} [∀ i, Fintype (X i)] {f : Bag X}

theorem within_left (hw : Within n a t) (h : ∀ i, m i ≤ a i) : Within n m t := by
  obtain ⟨k,hk⟩ := hw
  exact ⟨k, fun i => (h i).trans (hk i)⟩

theorem within_right (hw : Within n a t) (h : ∀ i, t i ≤ s i) : Within n a s := by
  obtain ⟨k,hk⟩ := hw
  exact ⟨k, fun i => (hk i).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (h i) 1))⟩

theorem sum_within (d q : ∀ i, Fin (a i) → ℕ)
    (ha : Within n a t) (hq : Within n (fun i => ∑ j, q i j) t)
    (hd : Within (n ∘ Sigma.fst) (fun j : Idx a => d j.1 j.2) (fun j => q j.1 j.2)) :
    Within n (fun i => ∑ j, d i j) t := by
  obtain ⟨k,hk⟩ := hd
  obtain ⟨l,hl⟩ := hq.add ha
  refine ⟨l+k,fun i => ?_⟩
  calc
    _ ≤ ∑ j, (q i j + 1) * ((n i).log2+2)^k := sum_le_sum (fun j _ => hk ⟨i,j⟩)
    _ = ((∑ j, q i j) + a i) * ((n i).log2+2)^k := by
      rw [← sum_mul, sum_add_distrib]; simp
    _ ≤ _ := by rw [pow_add, ← mul_assoc]; exact Nat.mul_le_mul_right _ (hl i)

theorem rows (h : Listed n e t X f) :
    ∃ (r : ∀ i, Fin (sizeOfBag X i) ≃ X i) (A : I → Val),
      Can n e t A ∧ FastN n A (sizeOfBag X) ∧
      Fast (n ∘ Sigma.fst) (ext A (sizeOfBag X))
        (fun j => Val.pair (e j.1) (f j.1 (r j.1 j.2))) := by
  obtain ⟨r,hr⟩ := h.build
  let a := sizeOfBag X
  let C (i : I) := Val.tab (fun j => f i (r i j))
  let A (i : I) := Val.pair (e i) (.pair (.nat (a i)) (C i))
  have hC : Fast n A (fun i => Val.pair (.nat (a i)) (C i)) := Can.snd _ _
  have he : Fast n A e := Can.fst _ _
  refine ⟨r,A,attach hr,Fast.fst hC, Fast.pair (Fast.extend he a) ?_⟩
  exact Fast.get (len := a ∘ Sigma.fst) (f := fun j k => f j.1 (r j.1 k))
    (Fast.extend (Fast.snd hC) a) (fun j => j.2) FastN.idx (h.poly.comp Sigma.fst)

theorem pack (r : ∀ i, Fin (m i) ≃ X i) (pm : Poly n m) (wm : Within n m t)
    (ha : Can n e t A) (fm : FastN n A m)
    (body : Fast (n ∘ Sigma.fst) (ext A m) (fun j => f j.1 (r j.1 j.2))) :
    Listed n e t X f := by
  have hm : m = sizeOfBag X := funext fun i => by
    simpa only [Fintype.card_fin] using Fintype.card_congr (r i)
  subst m
  refine ⟨pm,wm,r,chain ha (both (Fast.any fm t) ?_)⟩
  have hc := Can.tab (e := A) pm (fun i j => f i (r i j)) 0 body
  apply (Can.comp (Fast.pair .id fm) hc).mono
  simpa using wm

theorem fetch {J : Type} {E : J → Val} (p : J → I) (z : ∀ j, Fin (a (p j)))
    {v : ∀ i, Fin (a i) → Val} (h : Fast (n ∘ Sigma.fst) (ext A a) (fun j => v j.1 j.2))
    (hp : Fast (n ∘ p) E (A ∘ p)) (hz : FastN (n ∘ p) E (fun j => (z j).val)) :
    Fast (n ∘ p) E (fun j => v (p j) (z j)) :=
  Fast.comp (Fast.pair hp hz) (Fast.pull h (fun j => ⟨p j,z j⟩))

end Boost.Joint.ListFlat
