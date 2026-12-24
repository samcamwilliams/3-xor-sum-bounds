/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Pocket.Defs
import Submission.Joint.Mixed

noncomputable section
open scoped Classical
namespace Boost.Pocket
open Mid (Bits)
open Joint (Vec)

namespace Digits

variable {a b n p : ℕ}

def value (x : Bits n) : ℕ :=
  ∑ t, if x t = 0 then 0 else 2 ^ t.val

private lemma value_snoc (x : Bits n) (u : ZMod 2) :
    value (Fin.snoc x u : Bits (n+1)) = value x + if u = 0 then 0 else 2 ^ n := by
  rw [value, Fin.sum_univ_castSucc]
  simp [value]

private lemma value_surj (m : ℕ) (hm : m < 2 ^ n) : ∃ x : Bits n, value x = m := by
  induction n generalizing m with
  | zero =>
    have : m = 0 := by simpa using hm
    exact ⟨0, by simp [value, this]⟩
  | succ n ih =>
    rw [pow_succ] at hm
    by_cases h : m < 2 ^ n
    · obtain ⟨x, hx⟩ := ih m h
      exact ⟨Fin.snoc x 0, by simp [value_snoc, hx]⟩
    · obtain ⟨x, hx⟩ := ih (m - 2 ^ n) (by omega)
      exact ⟨Fin.snoc x 1, by simp [value_snoc, hx, Nat.sub_add_cancel (le_of_not_gt h)]⟩

lemma residue_surj [NeZero p] (hn : p ≤ 2 ^ n) (z : ZMod p) :
    ∃ x : Bits n, (value x : ZMod p) = z := by
  obtain ⟨x, hx⟩ := value_surj z.val ((ZMod.val_lt z).trans_le hn)
  exact ⟨x, by rw [hx, ZMod.natCast_zmod_val]⟩

private def readBits (r : Fin n → Fin a ⊕ Fin b) (x : Bits a) (y : Bits b) : Bits n :=
  fun t => Sum.elim x y (r t)

variable {c d : ℕ}

private def decode (p : ℕ) (e : ((Fin c ⊕ Fin d) × Fin n) ↪ (Fin a ⊕ Fin b))
    (x : Bits a) (y : Bits b) : (Fin c → ZMod p) × (Fin d → ZMod p) :=
  (fun i => value (readBits (fun t => e (.inl i, t)) x y),
   fun j => value (readBits (fun t => e (.inr j, t)) x y))

private lemma decode_surj [NeZero p] (hn : p < 2 ^ n)
    (e : ((Fin c ⊕ Fin d) × Fin n) ↪ (Fin a ⊕ Fin b))
    (z : (Fin c → ZMod p) × (Fin d → ZMod p)) :
    ∃ x y, decode p e x y = z := by
  choose digits hd using fun i : Fin c ⊕ Fin d => residue_surj hn.le (Sum.elim z.1 z.2 i)
  let w := Function.extend e (fun it => digits it.1 it.2) (fun _ => 0)
  let x : Bits a := fun i => w (.inl i)
  let y : Bits b := fun j => w (.inr j)
  have hw : Sum.elim x y = w := by funext i; cases i <;> rfl
  have he (i : Fin c ⊕ Fin d) : readBits (fun t => e (i, t)) x y = digits i := by
    funext t
    rw [readBits, hw]
    exact e.injective.extend_apply _ _ (i, t)
  refine ⟨x, y, Prod.ext ?_ ?_⟩
  · funext i
    simp only [decode, he]
    exact hd (.inl i)
  · funext j
    simp only [decode, he]
    exact hd (.inr j)


private lemma sum_value (i : Bits a) (x y z : Bits b)
    (h : ∀ k, (x k = y k ∧ z k = 0) ∨ (x k = z k ∧ y k = 0))
    (r : Fin n → Fin a ⊕ Fin b) :
    value (readBits r i x) = value (readBits r 0 y) + value (readBits r i z) := by
  simp only [value, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold readBits
  cases r t with
  | inl k => simp; rfl
  | inr k =>
    rcases h k with ⟨he, hz⟩ | ⟨he, hy⟩ <;> simp [*] <;> rfl

theorem decoder (p c d a b : ℕ) [Fact p.Prime] (hab : (c+d)*(Nat.log 2 p + 1) ≤ a+b) :
    ∃ D : Bits a → Bits b → Vec p c × Vec p d,
      (∀ v, ∃ i x, D i x = v) ∧
      ∀ i x y z, (∀ k, (x k = y k ∧ z k = 0) ∨ (x k = z k ∧ y k = 0)) →
        D i x = D 0 y + D i z := by
  have hc : Fintype.card ((Fin c ⊕ Fin d) × Fin (Nat.log 2 p + 1)) ≤
      Fintype.card (Fin a ⊕ Fin b) := by simpa using hab
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨decode p e, decode_surj (Nat.lt_pow_succ_log_self Nat.one_lt_two p) e, ?_⟩
  intro i x y z h
  apply Prod.ext <;> funext j <;>
    simp only [decode, Prod.fst_add, Prod.snd_add, Pi.add_apply, sum_value i x y z h, Nat.cast_add]

end Digits
end Boost.Pocket
