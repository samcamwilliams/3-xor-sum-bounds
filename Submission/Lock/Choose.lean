/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Lock.Harvest

noncomputable section
open scoped Classical
open Fintype (card)
open Finset
namespace Boost.Lock
open Mid (Bits)
open Joint (Vec)

private lemma counter {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] :
    (∑ x, if p x then 1 else 0 : ℕ) = card {x // p x} := by
  rw [Fintype.card_subtype,card_filter]

theorem extract {L I Z : Type} [Fintype L] [Nonempty L] [Fintype I] [Fintype Z]
    (p q : I → L → Prop) (h : card Z * 2 ≤ card I)
    (hp : ∀ i, card {l // ¬p i l} * 8 ≤ card L)
    (hq : ∀ i, card {l // ¬q i l} * 8 ≤ card L) :
    ∃ (l : L) (k : Z ↪ I), ∀ z, p (k z) l ∧ q (k z) l := by
  let count (l : L) := card {i // p i l ∧ q i l}
  have sum : (∑ l, count l)*2 ≥ card L * card I := by
    have aux (i : I) : card L ≤ (∑ l, if p i l ∧ q i l then 1 else 0 : ℕ)*2 := by
      have part : card L ≤ (∑ l, if p i l ∧ q i l then 1 else 0 : ℕ) +
          ((∑ l, if ¬p i l then 1 else 0 : ℕ) + (∑ l, if ¬q i l then 1 else 0 : ℕ)) := by
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine le_trans (b := ∑ _ : L, (1 : ℕ)) (by simp) (sum_le_sum fun l _ => ?_)
        by_cases a : p i l <;> by_cases b : q i l <;> simp [*]
      rw [counter (fun l => ¬p i l),counter (fun l => ¬q i l)] at part
      have := hp i
      have := hq i
      omega
    unfold count
    simp_rw [← counter]
    rw [sum_comm,sum_mul]
    exact le_trans (b := ∑ _ : I, card L) (by simp [mul_comm]) (sum_le_sum fun i _ => aux i)
  obtain ⟨l,hl⟩ : ∃ l, card Z ≤ count l := by
    by_contra! bad
    have ht := sum_lt_sum_of_nonempty univ_nonempty (fun l _ => bad l)
    simp only [sum_const,card_univ,smul_eq_mul] at ht
    exact (not_lt_of_ge sum) ((Nat.mul_lt_mul_of_pos_right ht (by decide : 0 < 2)).trans_le
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h))
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hl
  exact ⟨l,⟨fun z => (f z).val,fun _ _ he => f.injective (Subtype.ext he)⟩,fun z => (f z).property⟩

theorem constants {I : Type} [Fintype I] {p a b c m n f k h r : ℕ} [Fact p.Prime]
    (hp : 7 ≤ p) (X : I → Fin m → Fin (12501*n)) (Y : I → Fin f → Fin (12501*n))
    (xs : ∀ i, Function.Surjective (X i)) (ys : ∀ i, Function.Surjective (Y i))
    (xf : ∀ i, Small (X i) n) (yf : ∀ i, Small (Y i) n)
    (px : Packed p m n a b h r) (py : Packed p f n a c h r) (ht : p^k * 2 ≤ card I) :
    ∃ (L : Fin (12501*n) → Vec p a) (tag : Vec p k ↪ I) (u : I → Fin m → Vec p b) (v : I → Fin f → Vec p c),
      (∀ z, Function.Surjective fun x => (tally L (X (tag z)) x, tally (u (tag z)) id x)) ∧
      (∀ z, Function.Surjective fun y => (tally L (Y (tag z)) y, tally (v (tag z)) id y)) := by
  obtain ⟨L,tag,meet⟩ := extract (Z := Vec p k) (fun i => good b (X i)) (fun i => good c (Y i))
    (by simpa [Vec,ZMod.card] using ht)
    (fun i => failure hp (X i) (xs i) (xf i) px)
    (fun i => failure hp (Y i) (ys i) (yf i) py)
  choose u hu using fun z => (meet z).1
  choose v hv using fun z => (meet z).2
  refine ⟨L,tag,Function.extend tag u 0,Function.extend tag v 0,?_,?_⟩
  · intro z; rw [tag.injective.extend_apply]; exact hu z
  · intro z; rw [tag.injective.extend_apply]; exact hv z

end Boost.Lock
