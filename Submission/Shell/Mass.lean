/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Board
import Submission.Shell.Flag

noncomputable section
open scoped Classical
open Finset
namespace Boost.Shell
open Mid (Bits)
open Mid.FrameBuild (bits_card)

def R (J : ℕ) : ℕ := 1024 * (J+1)^2

variable {h J v b s M : ℕ}

private theorem priced_flag (hsize : J * v = h) (hJ : 0 < J)
    (A : Septs h → ℕ) (hA : (∑ x, A x) ≤ 128 * 2^M) :
    ∃ (L : Flag h J) (P : Septs h → ℕ),
      (∀ r, (univ.image (L.slot r)).card ≤ 7^(v*(J-r.val))) ∧
      (∑ x, P x) ≤ R J * 2^M ∧
      ∀ r x, x ∈ L.C r → (x = 0 → r = Fin.last J) →
        7^(v*(J-r.val)) * A x ≤ P x := by
  obtain ⟨C, slot, h0, hm, hl, he, hc, hw⟩ := random_flag J v h hsize hJ A _ hA
  let W (r : Fin (J+1)) (x : Septs h) : ℕ :=
    if x ∈ (C r).erase 0 then 7^(v*(J-r.val)) * A x else 0
  refine ⟨⟨C, slot, h0, hm, hl, he⟩, fun x => A x + ∑ r, W r x, hc, ?_, ?_⟩
  · rw [sum_add_distrib, sum_comm (s := (univ : Finset (Septs h))) (f := fun x r => W r x)]
    have hW (r : Fin (J+1)) : (∑ x, W r x) ≤ (J+1) * (128 * 2^M) := by
      simp only [W, ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
      exact hw r
    apply (Nat.add_le_add hA (sum_le_sum fun r _ => hW r)).trans
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    calc
      _ = (128 + 128 * (J+1)^2) * 2^M := by ring
      _ ≤ R J * 2^M := by
        apply Nat.mul_le_mul_right
        have hp : 0 < (J+1)^2 := pow_pos (Nat.succ_pos _) _
        unfold R
        omega
  · intro r x hx hz
    by_cases heq : x = 0
    · rw [hz heq, Fin.val_last, Nat.sub_self, mul_zero, pow_zero, one_mul]
      exact Nat.le_add_right _ _
    have hwx := single_le_sum (f := fun i => W i x) (fun _ _ => Nat.zero_le _)
      (mem_univ r)
    have hx' : x ∈ (C r).erase 0 := mem_erase.mpr ⟨heq, hx⟩
    rw [show W r x = _ from if_pos hx'] at hwx
    exact hwx.trans (Nat.le_add_left _ _)

private theorem product_price (L : Flag h J) (A P : Septs h → ℕ)
    (hP : ∀ r x, x ∈ L.C r → (x = 0 → r = Fin.last J) →
      7^(v*(J-r.val)) * A x ≤ P x) (a : Off L b s) :
    (7^(v*b))^s * (∏ i, A (a.val i)) ≤ ∏ i, P (a.val i) := by
  obtain ⟨r, hr, hx⟩ := boxFun_support L.zero L.mono L.last a.property.1 a.property.2
  have hd : v*b*s ≤ ∑ i, v*(J-(r i).val) := by
    rw [mul_assoc, ← mul_sum]
    exact Nat.mul_le_mul_left _ hr
  rw [← pow_mul]
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 7) hd)).trans
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_le_prod' fun i _ => hP _ _ (hx i).1 (hx i).2

private theorem off_price (L : Flag h J) (A P : Septs h → ℕ)
    (hp : (∑ x, P x) ≤ R J * 2^M)
    (hP : ∀ r x, x ∈ L.C r → (x = 0 → r = Fin.last J) →
      7^(v*(J-r.val)) * A x ≤ P x) (b s : ℕ) :
    (7^(v*b))^s * (∑ a : Off L b s, ∏ i, A (a.val i)) ≤ (R J * 2^M)^s := by
  rw [mul_sum]
  apply (sum_le_sum fun a _ => product_price L A P hP a).trans
  have hi : Set.InjOn (fun a : Off L b s => a.val) ↑(univ : Finset (Off L b s)) :=
    fun _ _ _ _ he => Subtype.ext he
  rw [← sum_image (f := fun w : Fin s → Septs h => ∏ i, P (w i)) hi]
  apply (sum_le_sum_of_subset (subset_univ _)).trans
  rw [← Fintype.prod_sum (κ := fun _ : Fin s => Septs h) (fun _ x => P x),
    prod_const, card_univ, Fintype.card_fin]
  exact Nat.pow_le_pow_left hp _

private theorem unscale {n k lower : ℕ} (low : 2^lower ≤ 7^v) (hk : k+n = M) (L : Flag h J)
    (A W : Septs h → ℕ) (hW : ∀ x, 2^k * W x ≤ A x)
    (ha : (7^(v*b))^s * (∑ a : Off L b s, ∏ i, A (a.val i)) ≤ (R J * 2^M)^s) :
    (∑ a : Off L b s, ∏ i, W (a.val i)) ≤ (R J * 2^(n-lower*b))^s := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (7^(v*b) * 2^k)^s by positivity)
  rw [mul_pow, mul_assoc, ← mul_pow (7^(v*b)) (2^k), ← mul_pow]
  calc
    _ ≤ (7^(v*b))^s * (∑ a : Off L b s, ∏ i, A (a.val i)) := by
      apply Nat.mul_le_mul_left
      rw [mul_sum]
      apply sum_le_sum
      intro a _
      have hprod := prod_le_prod' (s := univ) fun i _ => hW (a.val i)
      rwa [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at hprod
    _ ≤ (R J * 2^M)^s := ha
    _ ≤ _ := by
      apply Nat.pow_le_pow_left
      rw [show 7^(v*b) * 2^k * (R J * 2^(n-lower*b)) =
          R J * (2^k * (7^(v*b) * 2^(n-lower*b))) by ac_rfl, pow_mul 7]
      refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left low b))))
      rw [← pow_mul, ← pow_add, ← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

private theorem scaled_sum {k n : ℕ} (hk : k+n = M) (W : Septs h → ℕ)
    (hw : (∑ x, W x) ≤ 2^(n+5)) : (∑ x, 2^k * W x) ≤ 32 * 2^M := by
  rw [← mul_sum]
  apply (Nat.mul_le_mul_left _ hw).trans
  rw [← pow_add, ← add_assoc, hk, pow_add, mul_comm]
  exact le_rfl

theorem support_counts_aux {n m labelBits lower : ℕ} (hlabel : 7^h ≤ 2^labelBits) (low : 2^lower ≤ 7^v) (A D : Septs h → ℕ) (hsize : h = J*v)
    (hJ : 0 < J) (b : ℕ) (ha : (∑ x, A x) ≤ 2^(n+5)) (hd : (∑ x, D x) ≤ 2^(m+5)) :
    ∃ L : Flag h J, (∀ r, (univ.image (L.slot r)).card ≤ 7^(v*(J-r.val))) ∧
      ∀ s : ℕ, (∑ a : Off L b s, ∏ j, A (a.val j)) ≤ (R J * 2^(n-lower*b))^s ∧
        (∑ a : Off L b s, ∏ j, D (a.val j)) ≤ (R J * 2^(m-lower*b))^s ∧
        Fintype.card (Off L b s) ≤ (R J * 2^(labelBits-lower*b))^s := by
  let N := n + m + labelBits
  let W (x : Septs h) := 2^(m+labelBits) * A x + 2^(n+labelBits) * D x + 2^(n+m) * 1
  have ka : m+labelBits+n = N := by unfold N; omega
  have kd : n+labelBits+m = N := by unfold N; omega
  have kc : n+m+labelBits = N := rfl
  have hc : (∑ _x : Septs h, (1 : ℕ)) ≤ 2^(labelBits+5) := by
    simp only [sum_const, card_univ, smul_eq_mul, mul_one, septs_card]
    exact hlabel.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hw : (∑ x, W x) ≤ 128 * 2^N := by
    unfold W
    rw [sum_add_distrib, sum_add_distrib]
    apply (Nat.add_le_add (Nat.add_le_add (scaled_sum ka A ha) (scaled_sum kd D hd))
      (scaled_sum kc (fun _ => 1) hc)).trans
    omega
  obtain ⟨L, P, hrs, hp, hP⟩ := priced_flag hsize.symm hJ W hw
  refine ⟨L, hrs, fun s => ?_⟩
  have ht := off_price L W P hp hP b s
  refine ⟨unscale low ka L W A (fun x => ?_) ht, unscale low kd L W D (fun x => ?_) ht, ?_⟩
  · unfold W
    omega
  · unfold W
    omega
  · have hu := unscale low kc L W (fun _ => 1) (fun _ => Nat.le_add_left _ _) ht
    simpa using hu

theorem support_counts {G E : Type} [AddCommGroup G] [AddCommGroup E]
    {f d t o vv lower bodyBits labelBits free : ℕ} (B : Board G E f d h t o) (hlabel : 7^h ≤ 2^labelBits) (low : 2^lower ≤ 7^v) (upper : 7^v ≤ 2^vv) (hsize : h = J*v) (hJ : 0 < J)
    (_hb : b ≤ J) (ha : (∑ a, B.rotor.area a) ≤ 2^(bodyBits+5))
    (hd : (∑ a, (B.dual a).card) ≤ 2^(free+labelBits+5)) (_hz : (B.dual 0).card ≤ 2^f) :
    ∃ L : Flag h J, (∀ r, (univ.image (L.slot r)).card ≤ 2^(vv*(J-r.val))) ∧
      ∀ s : ℕ, (∑ a : Off L b s, ∏ j, B.rotor.area (a.val j)) ≤
          (R J * 2^(bodyBits-lower*b))^s ∧
        (∑ a : Off L b s, ∏ j, (B.dual (a.val j)).card) ≤ (R J * 2^(free+labelBits-lower*b))^s ∧
        Fintype.card (Off L b s) ≤ (R J * 2^(labelBits-lower*b))^s :=
 by
  obtain ⟨L, hs, hm⟩ := support_counts_aux hlabel low B.rotor.area (fun a => (B.dual a).card) hsize hJ b ha hd
  refine ⟨L,fun r => (hs r).trans ?_,hm⟩
  rw [pow_mul,pow_mul]; exact Nat.pow_le_pow_left upper _

#print axioms support_counts

end Boost.Shell
