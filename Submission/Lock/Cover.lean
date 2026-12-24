/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Lock.Pivot

noncomputable section
open scoped Classical
namespace Boost.Lock
open Fintype (card)

private abbrev Miss (S : Type) {G : Type} [AddCommGroup G] (R : Set G) :=
  {w : S → G // ∃ z : G, ∀ i, z - w i ∉ R}

private lemma countMiss (S : Type) [Fintype S] {G : Type} [AddCommGroup G]
    [Fintype G] (R : Set G) :
    card (Miss S R) ≤ card G * card {v // v ∉ R} ^ card S := by
  let code : Miss S R → G × (S → {v // v ∉ R}) := fun w =>
    (w.property.choose, fun i => ⟨w.property.choose - w.val i, w.property.choose_spec i⟩)
  let decode : G × (S → {v // v ∉ R}) → S → G := fun p i => p.1 - (p.2 i).val
  have recover (w : Miss S R) : decode (code w) = w.val := by
    funext i
    simp [decode, code]
  have inj : Function.Injective code := by
    intro w u he
    apply Subtype.ext
    rw [← recover w, ← recover u, he]
  simpa only [Fintype.card_prod, Fintype.card_fun] using Fintype.card_le_of_injective code inj

private lemma scaledMiss (S : Type) [Fintype S] {G : Type} [AddCommGroup G]
    [Fintype G] (R : Set G) {h : ℕ} (high : card G * 16 ≤ 2^(h * card S)) :
    card (Miss S R) * 16 * card G ≤
      card G * card G ^ card S + card {v // v ∉ R} * 2^(h+4) * card G ^ card S := by
  by_cases good : card {v // v ∉ R} * 2^h ≤ card G
  · have bound : card (Miss S R) * 16 ≤ card G ^ card S := by
      calc
        _ ≤ (card G * card {v // v ∉ R} ^ card S) * 16 :=
          Nat.mul_le_mul_right _ (countMiss S R)
        _ = card {v // v ∉ R} ^ card S * (card G * 16) := by ring
        _ ≤ card {v // v ∉ R} ^ card S * 2^(h * card S) := Nat.mul_le_mul_left _ high
        _ = (card {v // v ∉ R} * 2^h) ^ card S := by rw [mul_pow, pow_mul]
        _ ≤ _ := Nat.pow_le_pow_left good _
    apply le_add_right
    rw [mul_comm (card G)]
    exact Nat.mul_le_mul_right _ bound
  · have trivBound : card (Miss S R) ≤ card G ^ card S := by
      rw [← Fintype.card_fun]
      exact Fintype.card_subtype_le _
    apply le_add_left
    calc
      _ = card G * 16 * card (Miss S R) := by ring
      _ ≤ (card {v // v ∉ R} * 2^h) * 16 * card G ^ card S :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (le_of_not_ge good)) trivBound
      _ = _ := by rw [pow_add]; ring

theorem amplify {L T S A B : Type} [Fintype L] [Fintype T] [Fintype S]
    [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B] [Nonempty T]
    {h : ℕ} (rng : L → T → Set (A × B))
    (small : (∑ l, ∑ t, card {v // v ∉ rng l t}) * 2^(h+4) ≤ card L * card T * card (A × B))
    (high : card (A × B) * 16 ≤ 2^(h * card S)) :
    card {l : L × (S → A) // ¬ ∃ (t : T) (v : S → B), ∀ z : A × B,
      ∃ i : S, z - (l.2 i, v i) ∈ rng l.1 t} * 8 ≤ card (L × (S → A)) := by
  let Bad := {l : L × (S → A) // ¬ ∃ (t : T) (v : S → B), ∀ z : A × B,
    ∃ i : S, z - (l.2 i, v i) ∈ rng l.1 t}
  let Samples := Σ l : L, Σ t : T, Miss S (rng l t)
  let pack : Bad × T × (S → B) → Samples := fun ⟨l,t,v⟩ =>
    ⟨l.val.1, t, fun i => (l.val.2 i, v i), by
      have no : ¬ ∀ z : A × B, ∃ i : S, z - (l.val.2 i, v i) ∈ rng l.val.1 t :=
        fun hit => l.property ⟨t, v, hit⟩
      obtain ⟨z, hz⟩ := not_forall.mp no
      exact ⟨z, not_exists.mp hz⟩⟩
  have inj : Function.Injective pack := by
    rintro ⟨l,t,v⟩ ⟨u,s,w⟩ he
    let read : Samples → (L × (S → A)) × T × (S → B) := fun p =>
      ((p.1, fun i => (p.2.2.val i).1), p.2.1, fun i => (p.2.2.val i).2)
    have he' : (l.val,t,v) = (u.val,s,w) := congrArg read he
    obtain ⟨first, rest⟩ := Prod.mk.inj he'
    exact Prod.ext (Subtype.ext first) rest
  have projection : card Bad * (card T * card (S → B)) ≤
      ∑ l, ∑ t, card (Miss S (rng l t)) := by
    simpa only [Samples, Fintype.card_sigma, Fintype.card_prod] using
      Fintype.card_le_of_injective pack inj
  let N := card (A × B)
  let W := N ^ card S
  have total : (∑ l, ∑ t, card (Miss S (rng l t))) * 16 * N ≤
      card L * card T * N * W + (∑ l, ∑ t, card {v // v ∉ rng l t}) * 2^(h+4) * W := by
    have each := Finset.sum_le_sum (s := Finset.univ) (fun l _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun t _ => scaledMiss S (rng l t) high))
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Finset.sum_mul] at each
    simpa only [N, W, mul_assoc] using each
  have combined : card Bad * (card T * card (S → B)) * 16 * N ≤
      card L * card T * N * W + card L * card T * N * W :=
    (Nat.mul_le_mul_right N (Nat.mul_le_mul_right 16 projection)).trans
      (total.trans (Nat.add_le_add_left (Nat.mul_le_mul_right W small) _))
  change card Bad * 8 ≤ card (L × (S → A))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < card T * card (S → B) * 2 * N by
    dsimp [N]; positivity)
  calc
    _ = card Bad * (card T * card (S → B)) * 16 * N := by ring
    _ ≤ _ := combined
    _ = _ := by simp only [W, N, Fintype.card_prod, Fintype.card_fun, mul_pow]; ring

end Boost.Lock
