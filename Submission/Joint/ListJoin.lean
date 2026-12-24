/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.List

noncomputable section
open scoped Classical
open Finset
namespace Boost.Joint
open Offset Offset.Join

namespace Listed

private def joinEquiv {X Y : Type} {a b : ℕ} (r : Fin a ≃ X) (s : Fin b ≃ Y)
    (x : X → ℕ) (y : Y → ℕ) :
    Fin (Join.count (x ∘ r) (y ∘ s)) ≃ {z : X × Y // x z.1 = y z.2} :=
  (roster (widths (x ∘ r) (y ∘ s))).symm.trans <|
    (Equiv.sigmaCongrRight (fun u => (groupIndex (y ∘ s) (x (r u))).symm)).trans <|
    (Equiv.subtypeProdEquivSigmaSubtype (fun u v => y (s v) = x (r u))).symm.trans <|
    Equiv.subtypeEquiv (Equiv.prodCongr r s) (fun _ => eq_comm)

variable {I : Type} {n t v a b : I → ℕ} {e : I → Val}

private theorem enumerate (x : ∀ i, Fin (a i) → ℕ) (y : ∀ i, Fin (b i) → ℕ)
    (f : ∀ i, Fin (a i) → Val) (g : ∀ i, Fin (b i) → Val)
    (fa : FastN n e a) (pa : Poly n a) (fb : FastN n e b) (pb : Poly n b)
    (fx : FastN (n ∘ Sigma.fst) (ext e a) (fun j => x j.1 j.2))
    (px : Poly (n ∘ Sigma.fst) (fun j : Idx a => x j.1 j.2))
    (fy : FastN (n ∘ Sigma.fst) (ext e b) (fun j => y j.1 j.2))
    (py : Poly (n ∘ Sigma.fst) (fun j : Idx b => y j.1 j.2))
    (ff : Fast n e (fun i => .tab (f i))) (fg : Fast n e (fun i => .tab (g i))) :
    Poly n (fun i => Join.count (x i) (y i)) ∧
    Can n e (fun i => b i + a i + Join.count (x i) (y i))
      (fun i => .pair (.nat (Join.count (x i) (y i)))
        (.tab fun j => .pair (f i (left (x i) (y i) j)) (g i (right (x i) (y i) j)))) := by
  obtain ⟨D,hd,hg⟩ := group_ok y fb pb fy py
  let A (i : I) := Val.pair (e i) (D i)
  let d (i : I) := widths (x i) (y i)
  let m (i : I) := Join.count (x i) (y i)
  have he : Fast n A e := Can.fst _ _
  have hD : Fast n A D := Can.snd _ _
  have fd : FastN (n ∘ Sigma.fst) (ext A a) (fun j => d j.1 j.2) :=
    hg.size Sigma.fst (Fast.extend hD a) (Fast.comp (idx_comp he) fx) px
  have pd : Poly (n ∘ Sigma.fst) (fun j : Idx a => d j.1 j.2) :=
    (pb.comp Sigma.fst).mono fun _ => groupSize_le ..
  have pm : Poly n m := flat_poly d pa pd
  obtain ⟨F,hf,hflat⟩ := flatten_ok d (Fast.comp he fa) pa fd pd
  let B (i : I) := Val.pair (A i) (F i)
  have hA : Fast n B A := Can.fst _ _
  have hF : Fast n B F := Can.snd _ _
  have fm : FastN n B m := Fast.comp hF hflat.size
  let p := (Sigma.fst : Idx m → I)
  let u (j : Idx m) := left (x j.1) (y j.1) j.2
  let w (j : Idx m) := right (x j.1) (y j.1) j.2
  let r (j : Idx m) : Idx a := ⟨p j,u j⟩
  have fu : FastN (n ∘ p) (ext B m) (fun j => (u j).val) :=
    hflat.first p (Fast.extend hF m) (fun j => j.2) FastN.idx
  have hr : Fast (n ∘ p) (ext B m) (ext e a ∘ r) :=
    Fast.pair (Fast.extend (Fast.comp hA he) m) fu
  have fw : FastN (n ∘ p) (ext B m) (fun j => (w j).val) :=
    hg.lookup p (Fast.extend (Fast.comp hA hD) m) (Fast.comp hr (Fast.pull fx r)) (px.comp r)
      (fun j => ((roster (d (p j))).symm j.2).2)
      (hflat.second p (Fast.extend hF m) (fun j => j.2) FastN.idx)
  have henv := Fast.comp hA he
  have hleft := Fast.get (len := a ∘ p) (f := fun j => f (p j))
    (Fast.extend (Fast.comp henv ff) m) u fu (pa.comp p)
  have hright := Fast.get (len := b ∘ p) (f := fun j => g (p j))
    (Fast.extend (Fast.comp henv fg) m) w fw (pb.comp p)
  have htab := Can.tabBound (b := fun _ => 1) pm fm
    (fun i j => .pair (f i (left (x i) (y i) j)) (g i (right (x i) (y i) j)))
    (fun _ => Nat.one_pos) (Fast.any (Fast.pair hleft hright) _)
  refine ⟨pm, ((attach hd).comp (attach hf)).comp ?_⟩
  exact (Can.pair fm htab).le (fun i => by simp [m])

private theorem viaEquiv {Z : I → Type} [∀ i, Fintype (Z i)] (f : Bag Z)
    (m : I → ℕ) (r : ∀ i, Fin (m i) ≃ Z i) (pm : Poly n m)
    (h : Can n e (fun i => t i + v i + m i)
      (fun i => .pair (.nat (m i)) (.tab fun j => f i (r i j)))) :
    Listed n e (fun i => t i + v i + Fintype.card (Z i)) Z f := by
  have hm : m = sizeOfBag Z := funext fun i => by
    simpa only [Fintype.card_fin] using Fintype.card_congr (r i)
  subst m
  exact ⟨pm, Within.of_le fun _ => Nat.le_add_left .., r, h⟩

private theorem keyRead {X : I → Type} {f : Bag X} {E : I → Val}
    (r : ∀ i, Fin (a i) ≃ X i) (x : ∀ i, X i → ℕ)
    (he : Fast n E e) (pa : Poly n a)
    (hf : Fast n E (fun i => .tab (fun u => f i (r i u))))
    (fx : FastN (n ∘ Sigma.fst) (withRow e f) (fun j => x j.1 j.2)) :
    FastN (n ∘ Sigma.fst) (ext E a) (fun j => x j.1 (r j.1 j.2)) := by
  let p (j : Idx a) : Σ i, X i := ⟨j.1, r j.1 j.2⟩
  have hread := Fast.get (len := a ∘ (Sigma.fst : Idx a → I))
    (f := fun j u => f j.1 (r j.1 u)) (Fast.extend hf a) (fun j => j.2) FastN.idx
    (pa.comp Sigma.fst)
  exact Fast.comp (Fast.pair (Fast.extend he a) hread) (Fast.pull fx p)

private theorem charge {s : I → ℕ} (h : Within n a t) (hs : ∀ i, t i ≤ s i) : Within n a s := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k, fun i => (hk i).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hs i) _))⟩

theorem join {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {f : Bag X} {g : Bag Y} (hf : Listed n e t X f) (hg : Listed n e v Y g)
    (x : ∀ i, X i → ℕ) (y : ∀ i, Y i → ℕ)
    (fx : FastN (n ∘ Sigma.fst) (withRow e f) (fun j => x j.1 j.2))
    (px : Poly (n ∘ Sigma.fst) (fun j : Σ i, X i => x j.1 j.2))
    (fy : FastN (n ∘ Sigma.fst) (withRow e g) (fun j => y j.1 j.2))
    (py : Poly (n ∘ Sigma.fst) (fun j : Σ i, Y i => y j.1 j.2)) :
    Listed n e (fun i => t i + v i + Fintype.card {z : X i × Y i // x i z.1 = y i z.2})
      (fun i => {z : X i × Y i // x i z.1 = y i z.2})
      (fun i z => .pair (f i z.1.1) (g i z.1.2)) := by
  obtain ⟨r,hr⟩ := hf.build
  obtain ⟨s,hs⟩ := hg.build
  let E (i : I) := Val.pair (e i)
    (.pair (.pair (.nat (sizeOfBag X i)) (.tab (f i ∘ r i)))
           (.pair (.nat (sizeOfBag Y i)) (.tab (g i ∘ s i))))
  have he : Fast n E e := Can.fst _ _
  have hdata : Fast n E (fun i => Val.pair
      (.pair (.nat (sizeOfBag X i)) (.tab (f i ∘ r i)))
      (.pair (.nat (sizeOfBag Y i)) (.tab (g i ∘ s i)))) := Can.snd _ _
  have hfst := Fast.fst hdata
  have hsnd := Fast.snd hdata
  have hk := keyRead r x he hf.poly (Fast.snd hfst) fx
  have hl := keyRead s y he hg.poly (Fast.snd hsnd) fy
  obtain ⟨pm,ht⟩ := enumerate (fun i => x i ∘ r i) (fun i => y i ∘ s i)
    (fun i => f i ∘ r i) (fun i => g i ∘ s i)
    (Fast.fst hfst) hf.poly (Fast.fst hsnd) hg.poly hk
    (px.comp (fun j : Idx (sizeOfBag X) => ⟨j.1, r j.1 j.2⟩)) hl
    (py.comp (fun j : Idx (sizeOfBag Y) => ⟨j.1, s j.1 j.2⟩))
    (Fast.snd hfst) (Fast.snd hsnd)
  let m (i : I) := Join.count (x i ∘ r i) (y i ∘ s i)
  refine viaEquiv (t := t) (v := v) _ m (fun i => joinEquiv (r i) (s i) (x i) (y i)) pm ?_
  apply ((attach (Can.pair hr hs)).comp ht).mono
  let budget (i : I) := t i + v i + m i
  have ha : Within n (sizeOfBag X) budget := charge hf.size (fun i => by unfold budget; omega)
  have hb : Within n (sizeOfBag Y) budget := charge hg.size (fun i => by unfold budget; omega)
  exact Within.add (Within.of_le fun i => Nat.le_add_right _ _) <|
    Within.add (hb.add ha) (Within.of_le fun i => Nat.le_add_left _ _)

end Listed
end Boost.Joint

#print axioms Boost.Joint.Listed.join
