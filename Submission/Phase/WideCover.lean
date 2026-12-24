/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Phase.Supply

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Phase

set_option maxHeartbeats 1000000

variable {X G S L T A B : Type} [Fintype X] [Fintype G] [AddCommGroup G]
  [Fintype S] [Fintype L] [Fintype T] [Fintype A] [Fintype B]
  [AddCommGroup A] [AddCommGroup B] {h : ℕ}

private def covers (R : X → G → Prop) (w : S → G) : Prop :=
  ∀ i z, ∃ j, R i (z - w j)

private abbrev Failed (S : Type) (R : X → G → Prop) :=
  {w : S → G // ¬covers R w}

private theorem unionBound (R : X → G → Prop)
    (small : ∀ i, card {z // ¬R i z} * 2^h ≤ card G)
    (high : card X * card G * 16 ≤ 2^(h * card S)) :
    card (Failed S R) * 16 ≤ card G ^ card S := by
  let Codes := Σ i : X, G × (S → {z // ¬R i z})
  have witness (w : Failed S R) : ∃ i z, ∀ j, ¬ R i (z - w.val j) := by
    obtain ⟨i,hi⟩ := not_forall.mp w.property
    obtain ⟨z,hz⟩ := not_forall.mp hi
    exact ⟨i,z,not_exists.mp hz⟩
  choose index value spec using witness
  let code (w : Failed S R) : Codes :=
    ⟨index w, value w, fun j => ⟨value w - w.val j, spec w j⟩⟩
  let read (c : Codes) (j : S) := c.2.1 - (c.2.2 j).val
  have recover (w : Failed S R) : read (code w) = w.val := by
    funext j
    simp [read, code]
  have inj : Function.Injective code := by
    intro w u he
    apply Subtype.ext
    rw [← recover w, ← recover u, he]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(h * card S))
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Fintype.card_le_of_injective code inj))) ?_
  simp only [Codes, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun,
    Finset.sum_mul]
  calc
    _ ≤ ∑ _ : X, card G * (card G ^ card S) * 16 := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        _ = card G * ((card {z // ¬R i z} * 2^h) ^ card S) * 16 := by
          rw [mul_pow, pow_mul]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (small i) _))
    _ = card G ^ card S * (card X * card G * 16) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ high

theorem coverMany [Nonempty T] (R : L → T → X → A × B → Prop)
    (small : card {l : L × T // ¬∀ i, card {z // ¬R l.1 l.2 i z} * 2^h ≤ card (A × B)}
      * 16 ≤ card (L × T))
    (high : card X * card (A × B) * 16 ≤ 2^(h * card S)) :
    card {l : L × (S → A) // ¬ ∃ (t : T) (v : S → B), ∀ i z,
      ∃ j, R l.1 t i (z - (l.2 j, v j))} * 8 ≤ card (L × (S → A)) := by
  let Bad := {l : L × (S → A) // ¬ ∃ (t : T) (v : S → B), ∀ i z,
      ∃ j, R l.1 t i (z - (l.2 j, v j))}
  let Samples := Σ l : L × T, Failed S (R l.1 l.2)
  let pack : Bad × T × (S → B) → Samples := fun ⟨l,t,v⟩ =>
    ⟨(l.val.1,t), (fun j => (l.val.2 j, v j)), fun hit => l.property ⟨t,v,hit⟩⟩
  have inj : Function.Injective pack := by
    rintro ⟨l,t,v⟩ ⟨u,s,w⟩ he
    let read : Samples → (L × (S → A)) × T × (S → B) := fun p =>
      ((p.1.1, fun i => (p.2.val i).1), p.1.2, fun i => (p.2.val i).2)
    have he' : (l.val,t,v) = (u.val,s,w) := congrArg read he
    obtain ⟨first, rest⟩ := Prod.mk.inj he'
    exact Prod.ext (Subtype.ext first) rest
  let W := card (A × B) ^ card S
  let poor (l : L × T) := ¬∀ i, card {z // ¬R l.1 l.2 i z} * 2^h ≤ card (A × B)
  have each (l : L × T) : card (Failed S (R l.1 l.2)) * 16 ≤
      W + (if poor l then 1 else 0) * 16 * W := by
    by_cases hp : poor l
    · rw [if_pos hp, one_mul, mul_comm 16]
      apply le_add_left
      apply Nat.mul_le_mul_right
      unfold W
      rw [← Fintype.card_fun]
      exact Fintype.card_subtype_le _
    · exact le_add_right (unionBound _ (not_not.mp hp) high)
  have bound : card Samples * 16 ≤ card (L × T) * W + card (L × T) * W := by
    unfold Samples
    rw [Fintype.card_sigma, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun l _ => each l) ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Finset.sum_mul, ← Finset.sum_mul]
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_right
    change card {l // poor l} * 16 ≤ _ at small
    rwa [Fintype.card_subtype, Finset.card_filter] at small
  change card Bad * 8 ≤ _
  apply Nat.le_of_mul_le_mul_right _ (show 0 < card T * card (S → B) * 2 by positivity)
  calc
    _ = card (Bad × T × (S → B)) * 16 := by rw [Fintype.card_prod, Fintype.card_prod]; ring
    _ ≤ card Samples * 16 := Nat.mul_le_mul_right _ (Fintype.card_le_of_injective pack inj)
    _ ≤ _ := bound
    _ = _ := by simp only [W, Fintype.card_prod, Fintype.card_fun, mul_pow]; ring

end Boost.Phase
