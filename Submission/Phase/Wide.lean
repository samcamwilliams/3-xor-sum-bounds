/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Phase.WideCover

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Phase
open Mid (Bits)
open Joint (Vec)
open Lock

set_option maxHeartbeats 1000000

variable {m n r U V h : ℕ} {X : Type}

private theorem exteriorSize (f : Fin m → Fin n) (q : Fin n → Prop)
    (hr : card {i // ¬q i} = r) (size : ∀ i, card {j // f j = i} ≤ 6) :
    card {j // ¬q (f j)} ≤ 6*r := by
  have hm := pullCard f q size
  rw [hr] at hm
  rw [Fintype.card_subtype_compl, Fintype.card_fin]
  omega

private theorem grouped {A E D : Type} [Fintype A] [Fintype E] [DecidableEq D]
    (w : A → ℚ) (ext : A → E) (key : A → D) (P : A → Prop) [DecidablePred P]
    (nn : ∀ x, 0 ≤ w x) (low : (∑ x, w x) ≤ 1) (cap : card E ≤ 2^r)
    (small : ∀ d, (∑ x, if key x = d then w x else 0) * 2^U ≤ 1)
    (same : ∀ x y, P x → P y → ext x = ext y → key x = key y) :
    (∑ x, if P x then w x else 0) * 2^(U-r) ≤ 1 := by
  by_cases hu : U ≤ r
  · rw [Nat.sub_eq_zero_of_le hu, pow_zero, mul_one]
    exact le_trans (Finset.sum_le_sum fun x _ => by split <;> simp [nn]) low
  let mass (e : E) := ∑ x, if P x ∧ ext x = e then w x else 0
  have bound (e : E) : mass e * 2^U ≤ 1 := by
    by_cases he : ∃ y, P y ∧ ext y = e
    · obtain ⟨y,hy,rfl⟩ := he
      refine le_trans (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_)
        (by positivity)) (small (key y))
      by_cases hx : P x ∧ ext x = ext y
      · rw [if_pos hx, if_pos (same x y hx.1 hy hx.2)]
      · rw [if_neg hx]; split <;> simp [nn]
    · have hz : mass e = 0 := Finset.sum_eq_zero fun x _ => if_neg (not_exists.mp he x)
      simp [hz]
  have total : (∑ e, mass e) = ∑ x, if P x then w x else 0 := by
    unfold mass
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : P x <;> simp [hx]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < 2^r)
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega), ← total, Finset.sum_mul, one_mul]
  refine (Finset.sum_le_sum fun e _ => bound e).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact_mod_cast cap

private theorem push (f : Fin m → Fin n) (q : Fin n → Prop) (w : Bits m → ℚ)
    (g : ({j // q (f j)} → ZMod 2) → ℚ) :
    (∑ y, g y * shorten f q w y) = ∑ x, g (mainpart f q x) * w x := by
  simp only [shorten, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

private theorem viaEquiv {A B : Type} {i : Fintype A} {j : Fintype B}
    (e : A ≃ B) {g : A → ℕ} {k : B → ℕ} (same : ∀ x, g x = k (e x)) :
    (∑ x ∈ @Finset.univ A i, g x) = ∑ x ∈ @Finset.univ B j, k x := by
  let _ := i
  let _ := j
  exact Fintype.sum_equiv e g k same

private theorem insideCounts (f : Fin m → Fin n) (q : Fin n → Prop) (x : Bits m)
    (i : {i // q i}) : counts (inside f q) (mainpart f q x) i = counts f x i.val := by
  let e : {j // inside f q j = i} ≃ {j // f j = i.val} :=
    ⟨fun j => ⟨j.val.val, congrArg Subtype.val j.property⟩,
      fun j => ⟨⟨j.val, j.property.symm ▸ i.property⟩, Subtype.ext j.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  simp only [counts, weight, Finset.card_filter]
  apply viaEquiv e
  intro j
  rfl

private theorem sameSum {A : Type} {i j : Fintype A} {g k : A → ℚ}
    (same : ∀ x, g x = k x) :
    (∑ x ∈ @Finset.univ A i, g x) = ∑ x ∈ @Finset.univ A j, k x := by
  rw [Subsingleton.elim i j, funext same]

theorem shortened : Shortened := by
  intro m n r U V h X f q w ok hr size supply mask
  let ext (x : Bits m) := fun j : {j // ¬q (f j)} => x j.val
  have cap : card ({j // ¬q (f j)} → ZMod 2) ≤ 2^(6*r) := by
    rw [Fintype.card_fun, ZMod.card]
    exact Nat.pow_le_pow_right (by decide) (exteriorSize f q hr size)
  have total : (∑ y, shorten f q w y) = ∑ x, w x := by
    simpa using push f q w (fun _ => 1)
  have low : (∑ x, w x) ≤ 1 := (sameSum (fun _ => rfl)).trans_le supply.low
  refine ⟨⟨⟨?_,?_,?_⟩, ?_, ?_⟩,?_⟩
  · intro y
    exact Finset.sum_nonneg fun x _ => by split <;> simp [supply.nn]
  · intro y
    refine grouped (U := U) w ext id (fun x => mainpart f q x = y)
      supply.nn low cap (fun d => by simpa using supply.small d) ?_
    intro x z hx hz he
    funext j
    by_cases hj : q (f j)
    · exact congrFun (hx.trans hz.symm) ⟨j,hj⟩
    · exact congrFun he ⟨j,hj⟩
  · intro c
    have eq := push f q w (fun y => if counts (inside f q) y = c then 1 else 0)
    simp only [ite_mul, one_mul, zero_mul] at eq
    refine le_trans (le_of_eq (congrArg (· * 2^(V-6*r)) ((sameSum ?_).trans eq))) ?_
    · intro x; by_cases hx : counts (inside f q) x = c <;> simp [hx]
    refine grouped (U := V) w ext (counts f) _ supply.nn low cap ?_ ?_
    · intro d
      refine le_trans (le_of_eq (congrArg (· * 2^V) (sameSum ?_))) (supply.fiber d)
      intro x; by_cases hx : counts f x = d <;> simp [hx]
    intro x z hx hz he
    funext i
    by_cases hi : q i
    · have hh := congrFun (hx.trans hz.symm) (⟨i,hi⟩ : {i // q i})
      rw [insideCounts, insideCounts] at hh
      exact hh
    · unfold counts
      congr 1
      funext j
      exact congrFun he ⟨j.val, by rw [j.property]; exact hi⟩
  · apply supply.high.trans_eq
    apply congrArg (2 * ·)
    exact (sameSum fun _ => rfl).trans (total.symm.trans (sameSum fun _ => rfl))
  · exact ((sameSum fun _ => rfl).trans total).trans_le low
  · intro i
    have eq := push f q w (fun y => if cutOK f q w ok i y then 0 else 1)
    simp only [ite_mul, one_mul, zero_mul] at eq
    refine le_trans (le_of_eq (congrArg (· * 2^(h+10)) ((sameSum ?_).trans eq))) ?_
    · intro x; by_cases hx : cutOK f q w ok i x <;> simp [hx]
    refine le_trans (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_)
      (by positivity)) (show (∑ x, if ok i x then 0 else w x) * 2^(h+10) ≤ 1 from
        le_trans (le_of_eq (congrArg (· * 2^(h+10)) (sameSum (fun _ => rfl)))) (mask i))
    by_cases hx : ok i x
    · rw [if_pos hx]
      split
      · exact le_rfl
      · rename_i hn
        exact le_of_not_gt fun hp => hn ⟨x,hp,hx,rfl⟩
    · rw [if_neg hx]; split <;> simp [supply.nn]

variable {p a b : ℕ} [Fact p.Prime]

private theorem extendHits (f : Fin m → Fin n) (q : Fin n → Prop)
    (w : Bits m → ℚ) (ok : X → Bits m → Prop)
    (hr : card {i // ¬q i} = r) (size : ∀ i, card {j // f j = i} ≤ 6)
    (surj : Function.Surjective f) (L : Fin n → Vec p a)
    (T : {j // q (f j)} → Vec p b) (v : {i // ¬q i} → Vec p b)
    (hc : ∀ i z, ∃ s : {i // ¬q i}, ∃ u, cutOK f q w ok i u ∧
      core (inside f q) (fun k => L k.val) T u = z - (L s.val, v s)) :
    Hits b r f w ok L := by
  let e := Equiv.sumCompl (fun j => q (f j))
  let right (k : {j // ¬q (f j)}) := v (outside f q k)
  refine ⟨fun j => Sum.elim T right (e.symm j), ?_⟩
  intro i z
  obtain ⟨s,u,⟨x,hx,hox,hux⟩,hu⟩ := hc i z
  obtain ⟨k,hk⟩ : ∃ k, outside f q k = s := pullSurj f (fun i => ¬q i) surj s
  let tail (j : {j // ¬q (f j)}) : ZMod 2 := if j = k then 1 else 0
  let y := fun j => Sum.elim u tail (e.symm j)
  refine ⟨x,y,hx,hox,?_,?_⟩
  · have bound := exteriorSize f q hr size
    rw [Fintype.card_subtype] at bound
    refine le_trans (Finset.card_le_card ?_) bound
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hjq => ?_⟩
    let t : {j // q (f j)} := ⟨j,hjq⟩
    apply (Finset.mem_filter.mp hj).2
    change mainpart f q x t = y (e (.inl t))
    simp [hux,y]
  · have e₁ : ∀ j, f (e (.inl j)) = (inside f q j).val := fun _ => rfl
    have e₂ : ∀ j, f (e (.inr j)) = (outside f q j).val := fun _ => rfl
    simp only [tally,id_eq]
    rw [← Equiv.sum_comp e (fun j => if y j = 0 then 0 else L (f j)),
      ← Equiv.sum_comp e (fun j => if y j = 0 then 0 else Sum.elim T right (e.symm j)),
      Fintype.sum_sum_type,Fintype.sum_sum_type]
    have kk : f k.val = s.val := congrArg Subtype.val hk
    simpa [y,tail,e₁,e₂,right,hk,kk,core,ite_not,Prod.mk_add_mk] using eq_sub_iff_add_eq.mp hu

private theorem cardEq {A : Type} {i j : Fintype A} : @card A i = @card A j :=
  congrArg (@card A) (Subsingleton.elim _ _)

private theorem reduceCard {A B : Type} {P : A → Prop} {Q : B → Prop}
    {i : Fintype (Subtype P)} {j : Fintype (Subtype Q)}
    (e : A ≃ B) (imp : ∀ x, P x → Q (e x)) : @card _ i ≤ @card _ j :=
  @Fintype.card_le_of_injective _ _ i j (fun l => ⟨e l.val,imp _ l.property⟩)
    (fun _ _ he => Subtype.ext (e.injective (congrArg Subtype.val he)))

theorem wide : Wide := by
  intro m n r p a b h prime X fin f q w ok hr size surj high ready
  let e : (Fin n → Vec p a) ≃ ({i // q i} → Vec p a) × ({i // ¬q i} → Vec p a) :=
    ((Equiv.sumCompl q).symm.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let R (L : {i // q i} → Vec p a) (T : {j // q (f j)} → Vec p b)
      (i : X) (z : Vec p a × Vec p b) :=
    ∃ u, cutOK f q w ok i u ∧ core (inside f q) L T u = z
  have hc := coverMany (S := {i // ¬q i}) (h := h) R (by
    dsimp only at ready
    refine le_trans ?_ (ready.trans (le_of_eq cardEq))
    refine Nat.mul_le_mul_right _ (reduceCard (Equiv.refl _) ?_)
    intro l hl good
    apply hl
    intro i
    exact (Nat.mul_le_mul_right _ (le_of_eq cardEq)).trans (good i))
    (by rw [hr]; exact high)
  rw [Fintype.card_congr e]
  refine le_trans ?_ (hc.trans (le_of_eq cardEq))
  refine Nat.mul_le_mul_right 8 (reduceCard e ?_)
  rintro L hl ⟨T,v,hv⟩
  exact hl (extendHits f q w ok hr size surj L T v hv)

end Boost.Phase
