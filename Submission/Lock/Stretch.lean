/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Lock.Pivot

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Lock
open Mid (Bits)
open Joint (Vec)

variable {p a b m n : ℕ} [Fact p.Prime]

def good (b : ℕ) (idx : Fin m → Fin n) (L : Fin n → Vec p a) :=
  ∃ T : Fin m → Vec p b, Function.Surjective fun x : Bits m => (tally L idx x, tally T id x)

def core {S M : Type} [Fintype M] (idx : M → S) (L : S → Vec p a) (T : M → Vec p b)
    (x : M → ZMod 2) : Vec p a × Vec p b :=
  (∑ j, if x j = 0 then 0 else L (idx j), ∑ j, if x j = 0 then 0 else T j)

variable (idx : Fin m → Fin n) (q : Fin n → Prop)

abbrev inside : {j // q (idx j)} → {i // q i} := fun j => ⟨idx j.val,j.property⟩
abbrev outside : {j // ¬q (idx j)} → {i // ¬q i} := fun j => ⟨idx j.val,j.property⟩

lemma pullSurj (surj : Function.Surjective idx) : Function.Surjective (inside idx q) := by
  rintro ⟨i,hi⟩
  obtain ⟨j,rfl⟩ := surj i
  exact ⟨⟨j,hi⟩,rfl⟩

theorem extend (surj : Function.Surjective idx) (L : Fin n → Vec p a)
    (T : {j // q (idx j)} → Vec p b) (v : {i // ¬q i} → Vec p b)
    (hc : ∀ z : Vec p a × Vec p b, ∃ i : {i // ¬q i}, z - (L i.val, v i) ∈
      Set.range (core (inside idx q) (fun k => L k.val) T)) : good b idx L := by
  let e := Equiv.sumCompl (fun j => q (idx j))
  let right (k : {j // ¬q (idx j)}) := v (outside idx q k)
  refine ⟨fun j => Sum.elim T right (e.symm j), ?_⟩
  intro z
  obtain ⟨i,w,hw⟩ := hc z
  obtain ⟨k,hk⟩ : ∃ k, outside idx q k = i := pullSurj idx (fun i => ¬q i) surj i
  let y (j : {j // ¬q (idx j)}) : ZMod 2 := if j = k then 1 else 0
  let x := fun j => Sum.elim w y (e.symm j)
  refine ⟨x,?_⟩
  have e₁ : ∀ j, idx (e (.inl j)) = (inside idx q j).val := fun _ => rfl
  have e₂ : ∀ j, idx (e (.inr j)) = (outside idx q j).val := fun _ => rfl
  simp only [tally,id_eq]
  rw [← Equiv.sum_comp e (fun j => if x j = 0 then 0 else L (idx j)),← Equiv.sum_comp e (fun j => if x j = 0 then 0 else Sum.elim T right (e.symm j)),
    Fintype.sum_sum_type,Fintype.sum_sum_type]
  have kk : idx k.val = i.val := congrArg Subtype.val hk
  simpa [x,y,e₁,e₂,right,hk,kk,core,ite_not,Prod.mk_add_mk] using eq_sub_iff_add_eq.mp hw

theorem pullSize (i : {i // q i}) :
    card {x // inside idx q x = i} = card {j // idx j = i.val} := by
  apply Fintype.card_congr
  exact ⟨fun x => ⟨x.val.val, congrArg Subtype.val x.property⟩,
    fun j => ⟨⟨j.val, j.property.symm ▸ i.property⟩, Subtype.ext j.property⟩,
    fun _ => rfl, fun _ => rfl⟩

theorem pullCard (size : ∀ i, card {j // idx j = i} ≤ 6) :
    m ≤ card {j // q (idx j)} + 6 * card {i // ¬q i} := by
  let f := outside idx q
  have h : card {j // ¬q (idx j)} ≤ 6 * card {i // ¬q i} := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
    refine le_trans (b := ∑ _ : {i // ¬q i}, (6:ℕ)) (Finset.sum_le_sum fun i _ => ?_) ?_
    · refine le_trans ?_ ((pullSize idx (fun i => ¬q i) i).trans_le (size i.val))
      exact le_of_eq (congrArg (@card _) (Subsingleton.elim _ _))
    · simp [mul_comm]
  have he := Fintype.card_subtype_compl (fun j => q (idx j))
  rw [Fintype.card_fin] at he
  omega

theorem tally_add (L : Fin n → Vec p a) (x y z : Bits m)
    (h : ∀ j, (x j = y j ∧ z j = 0) ∨ (x j = z j ∧ y j = 0)) :
    tally L idx x = tally L idx y + tally L idx z := by
  rw [tally,tally,tally,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h i with ⟨he,hz⟩|⟨he,hy⟩ <;> simp [*]

end Boost.Lock
