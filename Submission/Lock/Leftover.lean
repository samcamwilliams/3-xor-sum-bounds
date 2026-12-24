/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Lock.Pivot

noncomputable section
open scoped Classical
namespace Boost.Lock
open Joint (Vec)
open Fintype (card)
open Finset

variable {X V R S : Type} [Fintype X] [Fintype V] [Fintype R] [Fintype S]
variable {p a : ℕ} [Fact p.Prime]

def dotHash (L : S → Vec p a) (c : S → ZMod p) := ∑ i, c i • L i

private theorem hashCollision {c d : S → ZMod p} (hd : c ≠ d) :
    (∑ L : S → Vec p a, if dotHash L c = dotHash L d then 1 else 0 : ℕ) * p^a ≤
      card (S → Vec p a) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hd
  let D (L : S → Vec p a) := dotHash L c - dotHash L d
  let shift (v : Vec p a) : S → Vec p a := fun j => if j = i then v else 0
  have add (L : S → Vec p a) (v : Vec p a) (e : S → ZMod p) :
      dotHash (L + shift v) e = dotHash L e + e i • v := by
    simp [dotHash, shift, smul_add, sum_add_distrib, smul_ite]
  let C := {L : S → Vec p a // dotHash L c = dotHash L d}
  let f (z : C × Vec p a) := z.1.val + shift z.2
  have eval (z : C × Vec p a) : D (f z) = (c i - d i) • z.2 := by
    unfold D f
    rw [add, add, z.1.property, sub_smul, add_sub_add_left_eq_sub]
  have inj : Function.Injective f := by
    intro x y he
    have he' := congrArg D he
    rw [eval, eval] at he'
    have hy : x.2 = y.2 := smul_right_injective _ (sub_ne_zero.mpr hi) he'
    unfold f at he
    rw [hy] at he
    exact Prod.ext (Subtype.ext (add_right_cancel he)) hy
  have hh := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod, show card (Vec p a) = p^a by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]] at hh
  unfold C at hh
  rwa [Fintype.card_subtype, card_filter] at hh

private theorem binMoment [DecidableEq V] (F : X → V) :
    card {v // v ∉ Set.range F} * (card X)^2 + card V * (card X)^2 ≤
    (card V)^2 * (∑ w : X × X, if F w.1 = F w.2 then 1 else 0 : ℕ) := by
  let n (v : V) : ℕ := ∑ x, if F x = v then 1 else 0
  have mass : ∑ v, n v = card X := by
    unfold n
    rw [sum_comm]
    simp
  have coll : ∑ v, n v ^ 2 = (∑ w : X × X, if F w.1 = F w.2 then 1 else 0 : ℕ) := by
    simp only [n, sq, sum_mul_sum, Fintype.sum_prod_type]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp [eq_comm]
  have point (v : V) : (if v ∉ Set.range F then 1 else 0) * (card X)^2 +
      2 * card X * card V * n v ≤ (card V)^2 * n v ^ 2 + (card X)^2 := by
    by_cases hv : v ∈ Set.range F
    · rw [if_neg (not_not.mpr hv), zero_mul, zero_add]
      nlinarith only [two_mul_le_add_sq (card X) (card V * n v)]
    · have hz : n v = 0 := sum_eq_zero fun x _ => if_neg (fun he => hv ⟨x, he⟩)
      simp [hz, hv]
  have h := sum_le_sum (s := univ) fun v _ => point v
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, mass, sum_add_distrib, ← mul_sum,
    coll, sum_const, card_univ, smul_eq_mul] at h
  rw [Fintype.card_subtype, card_filter]
  nlinarith only [h]

private theorem momentArith {N K A E H B D C : ℕ} (hn : 0 < N)
    (h₁ : K * (H * 2) ≤ N) (h₂ : E * A * (H * 2) ≤ N^2)
    (hm : D * N^2 + B * (K * N^2) ≤ K^2 * C)
    (hc : C * K ≤ B * (N^2 + E * A + N * K)) : D * H ≤ B * K := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < N^2 by positivity)
  have step : D * N^2 ≤ B * K * (E * A + N * K) := by
    nlinarith only [hm, Nat.mul_le_mul_left K hc]
  have avg : (E * A + N * K) * H ≤ N^2 := by
    nlinarith only [h₂, Nat.mul_le_mul_left N h₁]
  nlinarith only [Nat.mul_le_mul_right H step, Nat.mul_le_mul_left (B*K) avg]

private theorem averageBins [Nonempty X] [DecidableEq V] [DecidableEq X]
    (F : R → X → V) (E : X × X → Prop) [DecidablePred E] (A H : ℕ)
    (h₁ : card V * (H * 2) ≤ card X) (h₂ : card {w // E w} * A * (H * 2) ≤ (card X)^2)
    (hp : ∀ w : X × X, (∑ r, if F r w.1 = F r w.2 then 1 else 0 : ℕ) * card V ≤
      card R * (1 + (if E w then 1 else 0) * A + (if w.1 = w.2 then 1 else 0) * card V)) :
    (∑ r, card {v // v ∉ Set.range (F r)}) * H ≤ card R * card V := by
  have hm := sum_le_sum (s := univ) fun r _ => binMoment (F r)
  rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, smul_eq_mul, ← mul_sum] at hm
  refine momentArith Fintype.card_pos h₁ h₂ hm ?_
  have hc := sum_le_sum (s := univ) fun w _ => hp w
  have diag : (∑ w : X × X, if w.1 = w.2 then 1 else 0 : ℕ) = card X := by
    rw [Fintype.sum_prod_type]
    simp
  rw [← sum_mul, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_const,
    card_univ, smul_eq_mul, mul_one, Fintype.card_prod, ← sq, ← sum_mul, ← sum_mul, diag] at hc
  rw [sum_comm, Fintype.card_subtype, card_filter]
  exact hc

theorem hashPair {M : Type} [Fintype M] {b : ℕ}
    (c d : S → ZMod p) (u v : M → ZMod p) :
    (∑ r : (S → Vec p a) × (M → Vec p b),
      if (dotHash r.1 c, dotHash r.2 u) = (dotHash r.1 d, dotHash r.2 v) then 1 else 0 : ℕ)
      * (p^a * p^b) ≤
    card (S → Vec p a) * card (M → Vec p b) *
      (1 + (if c = d then 1 else 0) * p^a + (if u = v then 1 else 0) * (p^a * p^b)) := by
  rw [Fintype.sum_prod_type]
  by_cases hv : u = v
  · subst v
    have hle : (∑ L : S → Vec p a, ∑ T : M → Vec p b,
        if (dotHash L c, dotHash T u) = (dotHash L d, dotHash T u) then 1 else 0 : ℕ) ≤
        ∑ _L : S → Vec p a, ∑ _T : M → Vec p b, (1 : ℕ) := by
      exact sum_le_sum fun L _ => sum_le_sum fun T _ => by split <;> simp
    simp only [sum_const, card_univ, smul_eq_mul, mul_one] at hle
    exact Nat.mul_le_mul hle (by simp)
  have hh := hashCollision (a := b) hv
  have fac : (∑ L : S → Vec p a, ∑ T : M → Vec p b,
      if (dotHash L c, dotHash T u) = (dotHash L d, dotHash T v) then 1 else 0 : ℕ) =
      (∑ L : S → Vec p a, if dotHash L c = dotHash L d then 1 else 0 : ℕ) *
      (∑ T : M → Vec p b, if dotHash T u = dotHash T v then 1 else 0 : ℕ) := by
    rw [sum_mul_sum]
    refine sum_congr rfl fun L _ => sum_congr rfl fun T _ => ?_
    by_cases h : dotHash L c = dotHash L d <;> simp [h]
  rw [fac, mul_mul_mul_comm, if_neg hv, zero_mul, add_zero]
  by_cases hd : c = d
  · subst d
    simp only [if_true, sum_const, card_univ, smul_eq_mul, mul_one, one_mul]
    calc
      _ ≤ card (S → Vec p a) * p^a * card (M → Vec p b) := Nat.mul_le_mul_left _ hh
      _ ≤ _ := by nlinarith
  · rw [if_neg hd, zero_mul, add_zero, mul_one]
    exact Nat.mul_le_mul (hashCollision hd) hh

theorem leftover {M S : Type} [Fintype M] [Fintype S] {p a b h : ℕ} [Fact p.Prime]
    (idx : M → S) (X : (M → ZMod 2) → Prop) [Nonempty {x // X x}]
    (h₁ : p^(a+b)*2^(h+1) ≤ card {x // X x})
    (h₂ : let cnt (x : M → ZMod 2) (i : S) : ZMod p :=
            ∑ j : {j // idx j = i}, if x j.val = 0 then 0 else 1
          card {w : {x // X x} × {x // X x} // cnt w.1.val = cnt w.2.val} * p^a * 2^(h+1) ≤
            (card {x // X x})^2) :
    let dec (L : S → Vec p a) (T : M → Vec p b) (x : M → ZMod 2) : Vec p a × Vec p b :=
      ((∑ j, if x j = 0 then 0 else L (idx j)), (∑ j, if x j = 0 then 0 else T j))
    (∑ L : S → Vec p a, ∑ T : M → Vec p b, card {v // v ∉ Set.range (dec L T)}) * 2^h ≤
      card (S → Vec p a) * card (M → Vec p b) * card (Vec p a × Vec p b) := by
  intro dec
  let bit (x : M → ZMod 2) (j : M) : ZMod p := if x j = 0 then 0 else 1
  let cnt (x : M → ZMod 2) (i : S) : ZMod p := ∑ j : {j // idx j = i}, bit x j.val
  have inj : Function.Injective bit := by
    intro x y he
    funext j
    have eq := congrFun he j
    have bin : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases bin (x j) with hx | hx <;> rcases bin (y j) with hy | hy <;>
      simp [bit, hx, hy] at eq ⊢
  have dc (L : S → Vec p a) (T : M → Vec p b) (x : M → ZMod 2) :
      dec L T x = (dotHash L (cnt x), dotHash T (bit x)) := by
    apply Prod.ext
    · change (∑ j, if x j = 0 then 0 else L (idx j)) = dotHash L (cnt x)
      rw [← Fintype.sum_fiberwise idx (fun j => if x j = 0 then 0 else L (idx j))]
      unfold dotHash cnt
      refine sum_congr rfl fun i _ => ?_
      rw [sum_smul]
      refine sum_congr rfl fun j _ => ?_
      rw [j.property]
      by_cases hz : x j.val = 0 <;> simp [bit, hz]
    · change (∑ j, if x j = 0 then 0 else T j) = dotHash T (bit x)
      refine sum_congr rfl fun j _ => ?_
      by_cases hz : x j = 0 <;> simp [bit, hz]
  let F (r : (S → Vec p a) × (M → Vec p b)) := dec r.1 r.2
  let E (w : {x // X x} × {x // X x}) := cnt w.1.val = cnt w.2.val
  let G (r : (S → Vec p a) × (M → Vec p b)) (x : {x // X x}) := F r x.val
  have cv : card (Vec p a × Vec p b) = p^a * p^b := by
    simp only [Vec, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  suffices (∑ r, card {v // v ∉ Set.range (F r)}) * 2^h ≤
      card ((S → Vec p a) × (M → Vec p b)) * card (Vec p a × Vec p b) by
    rwa [Fintype.sum_prod_type, Fintype.card_prod] at this
  have smaller (r : (S → Vec p a) × (M → Vec p b)) :
      card {v // v ∉ Set.range (F r)} ≤ card {v // v ∉ Set.range (G r)} := by
    refine Fintype.card_le_of_injective (fun v => ⟨v.val, ?_⟩) ?_
    · rintro ⟨x, hx⟩
      exact v.property ⟨x.val,hx⟩
    · intro x y he
      have hv := congrArg Subtype.val he
      exact Subtype.ext hv
  refine le_trans (Nat.mul_le_mul_right _ (sum_le_sum fun r _ => smaller r)) ?_
  apply averageBins G E (p^a) (2^h)
  · rw [cv, ← pow_add, ← pow_succ]
    exact h₁
  · rw [← pow_succ]
    exact h₂
  · intro w
    rw [cv, Fintype.card_prod]
    have pair := hashPair (a := a) (b := b) (cnt w.1.val) (cnt w.2.val) (bit w.1.val) (bit w.2.val)
    simp only [G, F, dc, E]
    simpa only [inj.eq_iff, Subtype.val_inj] using pair

end Boost.Lock
