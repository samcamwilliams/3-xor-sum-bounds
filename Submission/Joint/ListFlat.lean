/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.ListFlatFilter

noncomputable section
open scoped Classical
open Finset
namespace Boost.Joint
open Offset Offset.Join ListFlat

variable {I : Type} {n a t : I → ℕ} {e A : I → Val}

theorem ListFlat.tabulate (q : ∀ i, Fin (a i) → ℕ) (G : ∀ i, Fin (a i) → Val)
    (ha : Can n e t A) (fa : FastN n A a) (pa : Poly n a) (wa : Within n a t)
    (wq : Within n (fun i => ∑ j, q i j) t)
    (body : Can (n ∘ Sigma.fst) (ext A a) (fun j => q j.1 j.2) (fun j => G j.1 j.2)) :
    ∃ B : I → Val, Can n e t B ∧ Fast n B A ∧
      Fast (n ∘ Sigma.fst) (ext B a) (fun j => G j.1 j.2) := by
  let T (i : I) := Val.tab (G i)
  let B (i : I) := Val.pair (A i) (T i)
  have hT : Can n A t T := by
    refine (Can.comp (Fast.pair .id fa) (Can.tab (e := A) pa G (fun j => q j.1 j.2) body)).mono ?_
    simp only [zero_add, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    exact wq.add wa
  have ht : Fast n B T := Can.snd _ _
  exact ⟨B,chain ha (attach hT), Can.fst _ _,
    Fast.get (len := a ∘ Sigma.fst) (f := fun j => G j.1)
      (Fast.extend ht a) (fun j => j.2) FastN.idx (pa.comp Sigma.fst)⟩

variable {X : I → Type} [∀ i, Fintype (X i)] {f : Bag X}

theorem Listed.bind (h : Listed n e t X f)
    {Y : (Σ i, X i) → Type} [∀ j, Fintype (Y j)] {g : Bag Y} {tn : (Σ i, X i) → ℕ}
    (inner : Listed (n ∘ Sigma.fst) (withRow e f) tn Y g) :
    Listed n e (fun i => t i + ∑ x : X i, tn ⟨i,x⟩)
      (fun i => Σ x : X i, Y ⟨i,x⟩)
      (fun i z => .pair (f i z.1) (g ⟨i,z.1⟩ z.2)) := by
  obtain ⟨r,A,ha,fa,hr⟩ := rows h
  obtain ⟨s,hs⟩ := inner.build
  let a := sizeOfBag X
  let z (j : Idx a) : Σ i, X i := ⟨j.1,r j.1 j.2⟩
  let d (i : I) (j : Fin (a i)) := sizeOfBag Y (z ⟨i,j⟩)
  let q (i : I) (j : Fin (a i)) := tn (z ⟨i,j⟩)
  let T (i : I) := t i + ∑ x : X i, tn ⟨i,x⟩
  have ht (i : I) : t i ≤ T i := Nat.le_add_right _ _
  have wa : Within n a T := within_right h.size ht
  have wq : Within n (fun i => ∑ j, q i j) T := by
    apply Within.of_le
    intro i
    exact ((r i).sum_comp (fun x => tn ⟨i,x⟩)).le.trans (Nat.le_add_left _ _)
  let m (i : I) := ∑ j, d i j
  have pd : Poly (n ∘ Sigma.fst) (fun j : Idx a => d j.1 j.2) := inner.poly.comp z
  have wm : Within n m T := by
    obtain ⟨k,hk⟩ := inner.size
    exact sum_within d q wa wq ⟨k, fun j => hk (z j)⟩
  let V (i : I) (j : Fin (a i)) (k : Fin (d i j)) := g (z ⟨i,j⟩) (s (z ⟨i,j⟩) k)
  let G (i : I) (j : Fin (a i)) := Val.pair (.nat (d i j)) (.tab (V i j))
  have hG : Can (n ∘ Sigma.fst) (ext A a) (fun j => q j.1 j.2) (fun j => G j.1 j.2) :=
    (Can.comp hr (hs.weaken z)).le (by simp [q])
  obtain ⟨B,hb,hA,fg⟩ := tabulate q G (ha.le ht) fa h.poly wa wq hG
  have fd : FastN (n ∘ Sigma.fst) (ext B a) (fun j => d j.1 j.2) := Fast.fst fg
  obtain ⟨D,hd,hflat⟩ := flatten_ok d (Fast.comp hA fa) h.poly fd pd
  let C (i : I) := Val.pair (B i) (D i)
  have hB : Fast n C B := Can.fst _ _
  have hD : Fast n C D := Can.snd _ _
  have fm : FastN n C m := Fast.comp hD hflat.size
  let u (j : Idx m) := (roster (d j.1)).symm j.2
  let l (j : Idx m) : Idx a := ⟨j.1,(u j).1⟩
  have fl : FastN (n ∘ Sigma.fst) (ext C m) (fun j => (u j).1.val) :=
    hflat.first Sigma.fst (Fast.extend hD m) (fun j => j.2) FastN.idx
  have fv : FastN (n ∘ Sigma.fst) (ext C m) (fun j => (u j).2.val) :=
    hflat.second Sigma.fst (Fast.extend hD m) (fun j => j.2) FastN.idx
  have hrow : Fast (n ∘ Sigma.fst) (ext C m) (ext B a ∘ l) := Fast.pair (Fast.extend hB m) fl
  have hfst := Fast.comp hrow (Fast.pull (Fast.comp (idx_comp hA) (Fast.snd hr)) l)
  have htG := Fast.comp hrow (Fast.pull (Fast.snd fg) l)
  have hsnd := Fast.get (len := fun j : Idx m => d j.1 (u j).1)
    (f := fun j => V j.1 (u j).1) htG (fun j => (u j).2) fv (pd.comp l)
  let R (i : I) : Fin (m i) ≃ (Σ x : X i, Y ⟨i,x⟩) :=
    (roster (d i)).symm.trans (Equiv.sigmaCongr (r i) (fun j => s (z ⟨i,j⟩)))
  exact pack R (flat_poly d h.poly pd) wm (chain hb ((attach hd).mono wa)) fm
    (Fast.pair hfst hsnd)

end Boost.Joint
