/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Lock.Stretch
import Submission.Lock.Count
import Submission.Lock.Leftover
import Submission.Lock.Cover

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Lock
open Mid (Bits)
open Joint (Vec)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

variable {p a b m n h r : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem bin {j : ℕ} : p^j ≤ 2^(j*(Nat.log 2 p+1)) := by
  rw [mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two p).le _

private theorem cardEq {A : Type} {h₁ h₂ : Fintype A} : @card A h₁ = @card A h₂ :=
  congrArg (@card A) (Subsingleton.elim _ _)

private theorem reduce {A B : Type} {h₁ : Fintype A} {h₂ : Fintype B}
    (f : A → B) (hf : Function.Injective f) : @card A h₁ ≤ @card B h₂ :=
  @Fintype.card_le_of_injective A B h₁ h₂ f hf

private theorem good_core {M S R : Type} [Fintype M] [Fintype S] [Fintype R] {d : ℕ}
    (hp : 7 ≤ p) (idx : M → S)
    (size : ∀ i, card {x // idx x = i} ≤ 6)
    (cap : card M ≤ 75006*n)
    (pay : (∑ i, avg (card {x // idx x = i})) + 32000*(d+n) ≤ 32000*card M)
    (hm : (a+b)*(Nat.log 2 p+1) + (h+25) ≤ card M)
    (hi : a*(Nat.log 2 p+1) + (h+25) ≤ d)
    (hr : (a+b)*(Nat.log 2 p+1) + 4 ≤ h * card R) :
    card {l : (S → Vec p a) × (R → Vec p a) //
      ¬ ∃ (t : M → Vec p b) (v : R → Vec p b), ∀ z : Vec p a × Vec p b,
      ∃ i : R, z - (l.2 i, v i) ∈ Set.range (core idx l.1 t)} * 8 ≤
    card ((S → Vec p a) × (R → Vec p a)) := by
  have H := amplify (h := h) (S := R) (A := Vec p a) (B := Vec p b) (L := S → Vec p a) (T := M → Vec p b)
    (fun l t => Set.range (core idx l t))
  have hs := score idx size cap pay
  have : Nonempty {x // typical idx d x} := Fintype.card_pos_iff.mp (by
    have := lt_of_lt_of_le (by positivity : 0 < 2^card M) hs
    omega)
  have lo := leftover (p := p) (a := a) (b := b) (h := h+4) idx (typical idx d)
  have lo' := lo (by
    apply (Nat.le_of_mul_le_mul_right _ (show 0 < 2^20 by decide))
    refine le_trans ?_ hs
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bin)).trans
    rw [← pow_add, ← pow_add, add_assoc]
    exact Nat.pow_le_pow_right (by decide) hm) (by
      intro cnt
      have co := countBound (u := a*(Nat.log 2 p+1)+(h+5)) hp idx size hs (by omega)
      refine le_trans ?_ co
      rw [mul_assoc]
      refine Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_right _ bin) ?_)
      rw [← pow_add])
  have hi' : card (Vec p a × Vec p b) * 16 ≤ 2^(h * card R) := by
    simp only [Fintype.card_prod,Vec,Fintype.card_fun,ZMod.card,Fintype.card_fin,← pow_add]
    apply (Nat.mul_le_mul_right _ bin).trans
    exact le_trans (le_of_eq (pow_add 2 _ 4).symm) (Nat.pow_le_pow_right (by decide) hr)
  have H' := H (by
    refine le_trans ?_ lo'
    refine Nat.mul_le_mul_right _ (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun t _ => ?_)
    exact le_of_eq cardEq) hi'
  refine le_trans ?_ H'
  exact Nat.mul_le_mul_right _ (le_of_eq cardEq)

structure Packed (p m n a b h r : ℕ) : Prop where
  main : (a+b)*(Nat.log 2 p+1) + (h+25) + 6*r ≤ m
  inv : a*(Nat.log 2 p+1) + (h+25) + 6*r ≤ 20379*n
  high : (a+b)*(Nat.log 2 p+1) + 4 ≤ h*r
  fit : r ≤ 12501*n

private theorem capLength {s : ℕ} (hs : s = 12501*n) (idx : Fin m → Fin s)
    (size : Small idx n) : m ≤ 75006*n := by
  have lim := Finset.sum_le_sum (s := Finset.univ) fun i _ => size.1 i
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv idx),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin, Fintype.card_fin] at lim
  omega

private theorem payment {s : ℕ} (idx : Fin m → Fin s) (q : Fin s → Prop)
    (size : Small idx n) (hm : m ≤ card {j // q (idx j)} + 6*r) (hr : 6*r ≤ 20379*n) :
    (∑ i, avg (card {j // inside idx q j = i})) + 32000*((20379*n-6*r)+n) ≤
      32000*card {j // q (idx j)} := by
  let fee := fun i => avg (card {j // idx j = i})
  have lim := size.2
  rw [Fintype.card_fin, ← Fintype.sum_subtype_add_sum_subtype q fee] at lim
  simp_rw [pullSize]
  change (∑ i : {i // q i}, fee i.val) + _ ≤ _
  omega

private theorem failure' {s : ℕ} (hs : s = 12501*n) (q : Fin s → Prop) (hs' : card {i // q i} = s-r)
    (hp : 7 ≤ p) (idx : Fin m → Fin s) (surj : Function.Surjective idx)
    (size : Small idx n) (packed : Packed p m n a b h r) :
    card {L : Fin s → Vec p a // ¬good b idx L} * 8 ≤ card (Fin s → Vec p a) := by
  have hr := Fintype.card_subtype_compl q
  have hm := pullCard idx q size.1
  rw [Fintype.card_fin, hs',Nat.sub_sub_self (hs.symm ▸ packed.fit : r ≤ s)] at hr
  rw [hr] at hm
  let e : (Fin s → Vec p a) ≃ ({i // q i} → Vec p a) × ({i // ¬q i} → Vec p a) :=
    ((Equiv.sumCompl q).symm.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have cap := capLength hs idx size
  have hc := good_core (a := a) (b := b) (h := h) (R := {i // ¬q i})
    (n := n) (d := 20379*n-6*r) hp (inside idx q) (by
      intro i
      exact le_trans (le_of_eq cardEq) ((pullSize idx q i).trans_le (size.1 i.val)))
    (by exact (Fintype.card_subtype_le _).trans ((Fintype.card_fin _).trans_le cap))
    (by
      refine le_trans ?_ (payment idx q size hm (by have := packed.inv; omega))
      apply Nat.add_le_add_right
      apply le_of_eq
      refine Finset.sum_congr rfl fun i _ => ?_
      apply congrArg avg
      exact cardEq)
    (by have := packed.main; omega) (by have := packed.inv; omega)
    (by rw [hr]; exact packed.high)
  rw [Fintype.card_congr e]
  refine le_trans ?_ (le_trans hc (le_of_eq cardEq))
  refine Nat.mul_le_mul_right 8 (reduce (fun L => ⟨e L.val,?_⟩) ?_)
  · rintro ⟨t,v,hv⟩
    exact L.property (extend idx q surj L.val t v hv)
  · exact fun _ _ he => Subtype.ext (e.injective (congrArg Subtype.val he))

theorem failure (hp : 7 ≤ p) (idx : Fin m → Fin (12501*n)) (surj : Function.Surjective idx)
    (size : Small idx n) (packed : Packed p m n a b h r) :
    card {L : Fin (12501*n) → Vec p a // ¬good b idx L} * 8 ≤ card (Fin (12501*n) → Vec p a) := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (12501*n))))
    (n := 12501*n-r) (by simp)
  apply failure' rfl (fun i => i ∈ s) _ hp idx surj size packed
  rw [← hs, ← Fintype.card_coe s]; exact cardEq

end Boost.Lock
