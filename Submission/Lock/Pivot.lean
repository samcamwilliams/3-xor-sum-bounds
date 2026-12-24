/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Pocket.Digits

noncomputable section
open scoped Classical
namespace Boost.Lock
open Mid (Bits)
open Joint (Vec)

variable {p a b c n t m : ℕ} [Fact p.Prime]

private lemma singleton_sum (F : Bits n → Vec p a)
    (split : ∀ x y z, (∀ k, (x k = y k ∧ z k = 0) ∨ (x k = z k ∧ y k = 0)) →
      F x = F y + F z) (x : Bits n) :
    F x = ∑ j, if x j = 0 then 0 else F (fun k => if k = j then 1 else 0) := by
  have hz : F 0 = 0 := by
    have h := split 0 0 0 (fun _ => Or.inl ⟨rfl, rfl⟩)
    simpa using h.symm
  have restrict (s : Finset (Fin n)) :
      F (fun k => if k ∈ s then x k else 0) =
        ∑ j ∈ s, if x j = 0 then 0 else F (fun k => if k = j then 1 else 0) := by
    induction s using Finset.induction_on with
    | empty => simp [show F (fun _ => 0) = 0 from hz]
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih]
      have h := split (fun k => if k ∈ insert j s then x k else 0)
        (fun k => if k = j then x j else 0) (fun k => if k ∈ s then x k else 0) (by
          intro k
          by_cases hk : k = j
          · subst k; left; simp [hj]
          · right; simp [hk])
      rw [h]
      rcases (show ∀ u : ZMod 2, u = 0 ∨ u = 1 by decide) (x j) with h0 | h1
      · simp [h0, show F (fun _ => 0) = 0 from hz]
      · simp [h1]
  simpa using restrict Finset.univ

theorem seed (hi : a * (Nat.log 2 p + 1) ≤ n) :
    ∃ L : Fin n → Vec p a, Function.Surjective
      (fun x : Bits n => ∑ j, if x j = 0 then 0 else L j) := by
  obtain ⟨D, onto, add⟩ := Pocket.Digits.decoder p a 0 0 n (by simpa using hi)
  let F : Bits n → Vec p a := fun x => (D 0 x).1
  have split : ∀ x y z, (∀ k, (x k = y k ∧ z k = 0) ∨ (x k = z k ∧ y k = 0)) →
      F x = F y + F z := fun x y z h => congrArg Prod.fst (add 0 x y z h)
  refine ⟨fun j => F (fun k => if k = j then 1 else 0), ?_⟩
  intro v
  obtain ⟨i, x, hx⟩ := onto (v, 0)
  have hi0 : i = 0 := Subsingleton.elim _ _
  rw [hi0] at hx
  exact ⟨x, (singleton_sum F split x).symm.trans (congrArg Prod.fst hx)⟩

def tally (L : Fin n → Vec p a) (idx : Fin m → Fin n) (x : Bits m) : Vec p a :=
  ∑ j, if x j = 0 then 0 else L (idx j)

private lemma section_equiv (idx : Fin m → Fin n) (surj : Function.Surjective idx) :
    ∃ e : Fin n ⊕ Fin (m-n) ≃ Fin m, ∀ j, idx (e (.inl j)) = j := by
  let f := Function.surjInv surj
  have left : Function.LeftInverse idx f := Function.surjInv_eq surj
  let first := Equiv.ofInjective f left.injective
  have other : Fintype.card {x // x ∉ Set.range f} = Fintype.card (Fin (m-n)) := by
    rw [Fintype.card_subtype_compl, ← Fintype.card_congr first]
    simp
  let last := (Fintype.equivOfCardEq other).symm
  exact ⟨(first.sumCongr last).trans (Equiv.sumCompl (· ∈ Set.range f)), left⟩

theorem pivotFamily (L : Fin n → Vec p a)
    (onto : Function.Surjective (fun x : Bits n => ∑ j, if x j = 0 then 0 else L j))
    {S : Type} (F : Bits t → S) (idx : S → Fin m → Fin n) (surj : ∀ s, Function.Surjective (idx s))
    (bound : (b+c)*(Nat.log 2 p+1) ≤ t + (m-n)) :
    ∃ D : S → Bits t → Bits m → Vec p a × Vec p b × Vec p c,
      (∀ v, ∃ i x, D (F i) i x = v) ∧
      (∀ s i x y z, (∀ k, (x k = y k ∧ z k = 0) ∨ (x k = z k ∧ y k = 0)) →
        D s i x = D s 0 y + D s i z) ∧ ∀ s i x, (D s i x).1 = tally L (idx s) x := by
  choose e hit using fun s => section_equiv (idx s) (surj s)
  obtain ⟨D, full, add⟩ := Pocket.Digits.decoder p b c t (m-n) bound
  let rest (s : S) : Bits m → Bits (m-n) := fun x j => x (e s (.inr j))
  refine ⟨fun s i x => (tally L (idx s) x, D i (rest s x)), ?_, ?_, fun _ _ _ => rfl⟩
  · intro v
    obtain ⟨i, w, hw⟩ := full v.2
    obtain ⟨u, hu⟩ := onto (v.1 - ∑ j, if w j = 0 then 0 else L (idx (F i) (e (F i) (.inr j))))
    let x : Bits m := fun k => Sum.elim u w ((e (F i)).symm k)
    have hr : rest (F i) x = w := by funext j; simp [rest, x]
    refine ⟨i, x, Prod.ext ?_ ?_⟩
    · change tally L (idx (F i)) x = v.1
      rw [tally, ← Equiv.sum_comp (e (F i)), Fintype.sum_sum_type]
      simp only [x, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, hit]
      exact eq_sub_iff_add_eq.mp hu
    · exact (congrArg (D i) hr).trans hw
  · intro s i x y z h
    apply Prod.ext
    · change tally L (idx s) x = tally L (idx s) y + tally L (idx s) z
      simp only [tally, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases h j with ⟨he, hz⟩ | ⟨he, hy⟩ <;> simp [*]
    · exact add i (rest s x) (rest s y) (rest s z) (fun j => h (e s (.inr j)))

end Boost.Lock
