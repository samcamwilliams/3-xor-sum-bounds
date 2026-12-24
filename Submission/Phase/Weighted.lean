/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Phase.Supply

noncomputable section
open scoped Classical
open Fintype (card)
open Finset
namespace Boost.Phase
open Joint (Vec)
open Lock

private theorem readWeight {T : Type} [Fintype T] {p : ℕ} [Fact p.Prime]
    (hp : 7 ≤ p) (hi : card T ≤ 6) (x : T → ZMod 2) :
    (∑ j, if x j = 0 then (0 : ZMod p) else 1).val = weight x := by
  have h := weight_le x
  have he : (∑ j, if x j = 0 then (0 : ZMod p) else 1) = (weight x : ZMod p) := by
    simp [weight, Finset.card_filter, Nat.cast_ite, ite_not]
  rw [he, ZMod.val_natCast_of_lt (by omega : weight x < p)]

private theorem pairBound {M S : Type} [Fintype M] [Fintype S] {p a b : ℕ} [Fact p.Prime]
    (hp : 7 ≤ p) (f : M → S) (size : ∀ i, card {j // f j = i} ≤ 6)
    (y x : M → ZMod 2) :
    (∑ r : (S → Vec p a) × (M → Vec p b),
      if core f r.1 r.2 y = core f r.1 r.2 x then (1 : ℚ) else 0) *
      card (Vec p a × Vec p b) ≤
    (card ((S → Vec p a) × (M → Vec p b)) : ℚ) *
      (1 + (if counts f y = counts f x then (p:ℚ)^a else 0) +
        (if y = x then (card (Vec p a × Vec p b) : ℚ) else 0)) := by
  let bit (z : M → ZMod 2) (j : M) : ZMod p := if z j = 0 then 0 else 1
  let cnt (z : M → ZMod 2) (i : S) : ZMod p := ∑ j : {j // f j = i}, bit z j.val
  have inj : Function.Injective bit := by
    intro u v he
    funext j
    have eq := congrFun he j
    have bin : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases bin (u j) with hx | hx <;> rcases bin (v j) with hy | hy <;>
      simp [bit, hx, hy] at eq ⊢
  have hc : cnt y = cnt x ↔ counts f y = counts f x := by
    have hv (z : M → ZMod 2) (i : S) : (cnt z i).val = counts f z i :=
      readWeight hp (size i) (fun j => z j.val)
    simp only [funext_iff, ← hv, (ZMod.val_injective p).eq_iff]
  have dc (L : S → Vec p a) (T : M → Vec p b) (z : M → ZMod 2) :
      core f L T z = (dotHash L (cnt z), dotHash T (bit z)) := by
    apply Prod.ext
    · change (∑ j, if z j = 0 then 0 else L (f j)) = dotHash L (cnt z)
      rw [← Fintype.sum_fiberwise f (fun j => if z j = 0 then 0 else L (f j))]
      unfold dotHash cnt
      refine sum_congr rfl fun i _ => ?_
      rw [sum_smul]
      refine sum_congr rfl fun j _ => ?_
      rw [j.property]
      by_cases hz : z j.val = 0 <;> simp [bit, hz]
    · change (∑ j, if z j = 0 then 0 else T j) = dotHash T (bit z)
      refine sum_congr rfl fun j _ => ?_
      by_cases hz : z j = 0 <;> simp [bit, hz]
  have cv : card (Vec p a × Vec p b) = p^a * p^b := by
    simp only [Vec, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have bound := hashPair (a := a) (b := b) (cnt y) (cnt x) (bit y) (bit x)
  simp only [hc, inj.eq_iff, ite_mul, one_mul, zero_mul] at bound
  simp only [dc, cv, Fintype.card_prod]
  exact_mod_cast bound

variable {Y V R C : Type} [Fintype Y] [Fintype V] [Fintype R] [DecidableEq V]

private def bucket (F : Y → V) (w : Y → ℚ) (v : V) := ∑ x, if F x = v then w x else 0

private def energy (F : Y → V) (w : Y → ℚ) :=
  ∑ x, w x * ((card V : ℚ) * bucket F w (F x) - ∑ y, w y)

private theorem total (F : Y → V) (w : Y → ℚ) : ∑ v, bucket F w v = ∑ y, w y := by
  unfold bucket
  rw [sum_comm]
  simp

private theorem squares (F : Y → V) (w : Y → ℚ) :
    ∑ v, ((card V : ℚ) * bucket F w v - ∑ y, w y)^2 = card V * energy F w := by
  have coll : ∑ v, bucket F w v ^ 2 = ∑ x, w x * bucket F w (F x) := by
    simp only [sq]
    conv_lhs => arg 2; ext v; lhs; unfold bucket
    simp only [sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp
  simp only [energy, sub_sq, mul_pow, mul_sub, sum_sub_distrib, sum_add_distrib,
    ← mul_sum, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, total, coll]
  simp_rw [← mul_assoc, mul_comm (w _) (card V : ℚ), mul_assoc]
  rw [← mul_sum]
  ring

private theorem average [DecidableEq Y] [DecidableEq C]
    (F : R → Y → V) (w : Y → ℚ) (c : Y → C) (P D : ℚ)
    (hd : 0 ≤ D) (nn : ∀ x, 0 ≤ w x) (low : ∑ x, w x ≤ 1)
    (small : ∀ x, w x * card V * D ≤ 1)
    (fiber : ∀ z, (∑ y, if c y = z then w y else 0) * P * D ≤ 1)
    (pair : ∀ y x, (∑ r, if F r y = F r x then (1 : ℚ) else 0) * card V ≤
      (card R : ℚ) * (1 + (if c y = c x then P else 0) +
        (if y = x then (card V : ℚ) else 0))) :
    (∑ r, energy (F r) w) * D ≤ (card R : ℚ) * 2 := by
  have localBound (x : Y) :
      (∑ r, ((card V : ℚ) * bucket (F r) w (F r x) - ∑ y, w y)) * D ≤ (card R : ℚ) * 2 := by
    have rearr (t a b d : ℚ) : t * (a * (1 + b + d)) = a * (t + t*b + t*d) := by ring
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    unfold bucket
    rw [sum_comm, mul_comm (card V : ℚ)]
    have main : (∑ y, ∑ r, if F r y = F r x then w y else 0) * (card V : ℚ) ≤
        (card R : ℚ) * ((∑ y, w y) + (∑ y, if c y = c x then w y else 0) * P + w x * card V) := by
      have bound := sum_le_sum (s := univ) fun y _ => mul_le_mul_of_nonneg_left (pair y x) (nn y)
      simp_rw [rearr, ← mul_assoc, mul_sum, mul_ite, mul_one, mul_zero] at bound
      simp only [← sum_mul, ← mul_sum, sum_add_distrib, sum_ite_eq', mem_univ, if_true] at bound
      simp only [sum_mul, ite_mul, zero_mul] at bound ⊢
      exact bound
    nlinarith only [mul_le_mul_of_nonneg_right main hd,
      mul_le_mul_of_nonneg_left (add_le_add (fiber (c x)) (small x)) (Nat.cast_nonneg (α := ℚ) (card R))]
  unfold energy
  rw [sum_comm, sum_mul]
  calc
    _ ≤ ∑ x, w x * ((card R : ℚ) * 2) := by
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (localBound x) (nn x)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left (by positivity) low

private theorem badEnergy [Nonempty V] (F : Y → V) (w : Y → ℚ) (ok : Y → Prop)
    (h : ℕ) (nn : ∀ x, 0 ≤ w x) (high : 1 ≤ 2 * ∑ x, w x)
    (masked : (∑ x, if ok x then 0 else w x) * 2^(h+10) ≤ 1)
    (bad : ¬ card {v // ¬∃ x, ok x ∧ F x = v} * 2^h ≤ card V) :
    32 ≤ energy F w * 2^(h+10) := by
  let removed (x : Y) := if ok x then (0 : ℚ) else w x
  let miss (v : V) := ¬∃ x, ok x ∧ F x = v
  have pos : 0 < (card V : ℚ) := by exact_mod_cast Fintype.card_pos
  have point (v : V) : (if miss v then (1 : ℚ) else 0) ≤
      16 * ((card V : ℚ) * bucket F w v - ∑ y, w y)^2 + 4 * card V * bucket F removed v := by
    have rn : 0 ≤ bucket F removed v := by
      refine sum_nonneg fun x _ => ?_
      unfold removed
      split_ifs <;> simp [nn]
    have hn := mul_nonneg (show 0 ≤ 4 * (card V : ℚ) by positivity) rn
    by_cases hm : miss v
    · rw [if_pos hm]
      have eq : bucket F removed v = bucket F w v := by
        refine sum_congr rfl fun x _ => ?_
        by_cases he : F x = v
        · simp [he, removed, show ¬ok x from fun hx => hm ⟨x,hx,he⟩]
        · simp [he]
      rw [eq] at hn ⊢
      by_cases he : 1 ≤ 4 * (card V : ℚ) * bucket F w v
      · exact he.trans (le_add_of_nonneg_left (by positivity))
      · have hl : (1 : ℚ)/4 ≤ ∑ y, w y - (card V : ℚ) * bucket F w v := by linarith
        nlinarith only [hn, pow_le_pow_left₀ (by norm_num) hl 2]
    · rw [if_neg hm]
      exact add_nonneg (by positivity) hn
  have bound := sum_le_sum (s := univ) fun v _ => point v
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, total, squares] at bound
  have many : (card V : ℚ) < (∑ v, if miss v then (1 : ℚ) else 0) * 2^h := by
    have hb : card V < card {v // miss v} * 2^h := lt_of_not_ge bad
    rw [Fintype.card_subtype, card_filter] at hb
    exact_mod_cast hb
  change (∑ x, removed x) * 2^(h+10) ≤ 1 at masked
  rw [pow_add] at masked ⊢
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [mul_le_mul_of_nonneg_right bound (show 0 ≤ (2:ℚ)^h by positivity), many,
    mul_le_mul_of_nonneg_left masked pos.le, pos]

private theorem fewBad [Nonempty V] (F : R → Y → V) (w : Y → ℚ) (bad : R → Prop)
    [DecidablePred bad] (D : ℚ)
    (hd : 0 ≤ D) (avg : (∑ r, energy (F r) w) * D ≤ (card R : ℚ) * 2)
    (large : ∀ r, bad r → 32 ≤ energy (F r) w * D) :
    card {r // bad r} * 16 ≤ card R := by
  have step (r : R) : (if bad r then (1 : ℚ) else 0) * 32 ≤ energy (F r) w * D := by
    by_cases hb : bad r
    · rw [if_pos hb, one_mul]; exact large r hb
    rw [if_neg hb, zero_mul]
    apply mul_nonneg _ hd
    apply nonneg_of_mul_nonneg_right _ (show 0 < (card V : ℚ) by exact_mod_cast Fintype.card_pos)
    rw [← squares]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have bound := sum_le_sum (s := univ) fun r _ => step r
  rw [← sum_mul, ← sum_mul] at bound
  rw [Fintype.card_subtype, card_filter]
  have hh : (∑ r, if bad r then (1 : ℚ) else 0) * 16 ≤ (card R : ℚ) := by linarith
  exact_mod_cast hh

theorem weighted : Weighted := by
  intro M S X _ _ U V p a b h _ hp f w ok hw hm size hu hv
  let F (r : (S → Vec p a) × (M → Vec p b)) := core f r.1 r.2
  have slack : 2^(h+10) ≤ (2:ℕ)^(h+20) := Nat.pow_le_pow_right (by decide) (by omega)
  have hu' : (card (Vec p a × Vec p b) : ℚ) * 2^(h+10) ≤ 2^U := by
    have cv : card (Vec p a × Vec p b) = p^(a+b) := by
      simp only [Vec, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_add]
    rw [cv]
    exact_mod_cast (Nat.mul_le_mul_left _ slack).trans hu
  have hv' : (p:ℚ)^a * 2^(h+10) ≤ 2^V := by
    exact_mod_cast (Nat.mul_le_mul_left _ slack).trans hv
  refine fewBad F w (fun r => ¬Ready f b h ok r.1 r.2) (2^(h+10)) (by positivity) ?_ ?_
  · refine average F w (counts f) ((p:ℚ)^a) _ (by positivity) hw.nn hw.low ?_ ?_
      (pairBound hp f size)
    · intro x
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hu' (hw.nn x)).trans (hw.small x)
    · intro c
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left hv' (sum_nonneg fun x _ => ?_)).trans ?_
      · split <;> simp [hw.nn]
      · have eq : (∑ x, if counts f x = c then w x else 0) =
            ∑ x, @ite ℚ (counts f x = c) (Classical.propDecidable _) (w x) 0 := by
          refine sum_congr rfl fun x _ => ?_
          by_cases he : counts f x = c <;> simp [he]
        rw [eq]
        exact hw.fiber c
  · intro r hr
    unfold Ready at hr
    obtain ⟨i, hi⟩ := not_forall.mp hr
    exact badEnergy (F r) w (ok i) h hw.nn hw.high (hm i) hi

end Boost.Phase
