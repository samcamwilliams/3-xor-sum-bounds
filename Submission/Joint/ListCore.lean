/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.List

noncomputable section
open scoped Classical
open Finset
namespace Boost.Joint
open Tensor

variable {I J : Type} {n t v : I → ℕ} {e : I → Val}
  {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] {f : Bag X} {g : Bag Y}

theorem Listed.le (h : Listed n e t X f) (h' : ∀ i, t i ≤ v i) : Listed n e v X f := by
  rcases h with ⟨hp,⟨a,ha⟩,r,hr⟩
  exact ⟨hp,⟨a,fun i => (ha i).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (h' i) 1))⟩,
    r,hr.le h'⟩

theorem Listed.pull (h : Listed n e t X f) (p : J → I) {d : J → Val}
    (hd : Fast (n ∘ p) d (e ∘ p)) :
    Listed (n ∘ p) d (t ∘ p) (fun j => X (p j)) (fun j => f (p j)) := by
  rcases h with ⟨hp,⟨a,ha⟩,r,hr⟩
  exact ⟨hp.comp p, ⟨a,fun j => ha (p j)⟩,fun j => r (p j),
    (Can.comp hd (hr.weaken p)).le (by simp)⟩

theorem Listed.change (h : Listed n e t X f) {d : I → Val} (hd : Fast n d e) :
    Listed n d t X f := h.pull id hd

theorem Listed.go (h : Listed n e t X f) {a : I → Val}
    (body : ∀ (r : ∀ i, Fin (Fintype.card (X i)) ≃ X i) (env : I → Val),
      Fast n env e → FastN n env (sizeOfBag X) →
      Fast (n ∘ Sigma.fst) (ext env (sizeOfBag X))
        (withRow e f ∘ fun j => ⟨j.1,r j.1 j.2⟩) → Can n env t a) : Can n e t a := by
  obtain ⟨r,hr⟩ := h.build
  refine serial (keep hr) (body r _ (Can.fst ..) (Fast.fst (Can.snd ..)) ?_)
  refine Fast.pair (Fast.extend (Can.fst ..) _) ?_
  exact Fast.get (f := fun (i : Idx (sizeOfBag X)) j => f i.1 (r i.1 j)) (Fast.extend (Fast.snd (Can.snd ..)) _)
    (fun j => j.2) FastN.idx (h.poly.comp Sigma.fst)

theorem Listed.map (h : Listed n e t X f) (r : ∀ i, X i ≃ Y i)
    (hg : Fast (n ∘ Sigma.fst) (withRow e f) (fun j => g j.1 (r j.1 j.2))) : Listed n e t Y g := by
  have hs : sizeOfBag Y = sizeOfBag X := funext fun i => Fintype.card_congr (r i).symm
  let q (i : I) := finCongr (Fintype.card_congr (r i).symm)
  obtain ⟨s,hs'⟩ := h.build
  refine ⟨hs.symm ▸ h.poly, hs.symm ▸ h.size, fun i => ((q i).trans (s i)).trans (r i), ?_⟩
  apply serial (keep hs')
  have fl : FastN n (fun i => .pair (e i) (.pair (.nat (sizeOfBag X i))
      (.tab fun j => f i (s i j)))) (sizeOfBag X) := Fast.fst (Can.snd ..)
  have fl' := fl.congr (v := fun i => .nat (sizeOfBag Y i)) (fun i => congrArg Val.nat (congrFun hs.symm i))
  have hp : Poly n (sizeOfBag Y) := hs.symm ▸ h.poly
  let env i := Val.pair (e i) (.pair (.nat (sizeOfBag X i)) (.tab fun j => f i (s i j)))
  let p : Idx (sizeOfBag Y) → Σ i, X i := fun j => ⟨j.1,s j.1 (q j.1 j.2)⟩
  have fe : Fast (n ∘ Sigma.fst) (ext env (sizeOfBag Y)) (withRow e f ∘ p) := by
    refine Fast.pair (Fast.extend (Can.fst ..) _) ?_
    exact Fast.get (f := fun (j : Idx (sizeOfBag Y)) k => f j.1 (s j.1 k)) (Fast.extend (Fast.snd (Can.snd ..)) _)
      (fun j => q j.1 j.2) FastN.idx (h.poly.comp Sigma.fst)
  have tab := Can.tabBound (b := fun _ => 1) hp fl' (fun i j => g i (r i (s i (q i j))))
    (fun _ => Nat.one_pos) (Fast.any (pullFast p fe hg) _)
  exact (Can.pair fl' tab).mono (by simp only [zero_add,mul_one,hs]; exact h.size)

theorem Listed.recode (h : Listed n e t X f) {b : Bag X}
    (hb : Fast (n ∘ Sigma.fst) (withRow e f) (fun j => b j.1 j.2)) : Listed n e t X b :=
  h.map (fun _ => Equiv.refl _) hb

theorem Listed.sum (h : Listed n e t X f) (w : ∀ i, X i → ℤ)
    (fw : FastZ (n ∘ Sigma.fst) (withRow e f) (fun j => w j.1 j.2)) :
    Can n e t (fun i => .num (∑ x, w i x)) := by
  apply h.go
  intro r env _ fl fe
  let p : Idx (sizeOfBag X) → Σ i, X i := fun j => ⟨j.1,r j.1 j.2⟩
  exact ((Can.sum h.poly fl (fun i j => w i (r i j)) (pullFast p fe fw)).mono h.size).congr
    fun i => congrArg Val.num ((r i).sum_comp (w i))

def histogram {A : Type} [Fintype A] (key : A → ℕ) (w : A → ℤ) :=
  Val.arr fun k => .num (∑ x, if key x = k then w x else 0)

theorem Listed.hist (h : Listed n e t X f) (key : ∀ i, X i → ℕ) (w : ∀ i, X i → ℤ)
    (fk : FastN (n ∘ Sigma.fst) (withRow e f) (fun j => key j.1 j.2))
    (pk : Poly (n ∘ Sigma.fst) (fun j : Σ i, X i => key j.1 j.2))
    (fw : FastZ (n ∘ Sigma.fst) (withRow e f) (fun j => w j.1 j.2)) :
    Can n e t (fun i => histogram (key i) (w i)) := by
  apply h.go
  intro r env _ fl fe
  let p : Idx (sizeOfBag X) → Σ i, X i := fun j => ⟨j.1,r j.1 j.2⟩
  refine ((Can.histFast h.poly fl (fun i j => key i (r i j)) (fun i j => w i (r i j))
    (pk.comp p) (pullFast p fe (Fast.pair fk fw))).mono h.size).congr ?_
  exact fun i => congrArg Val.arr (funext fun k => congrArg Val.num ((r i).sum_comp
    (fun x => if key i x = k then w i x else 0)))

end Boost.Joint
