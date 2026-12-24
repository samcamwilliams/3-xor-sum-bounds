/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.ShiftDiff
import Submission.Offset.Scatter

noncomputable section
open scoped Classical
namespace Boost.Offset.Translate
open Finset

variable {A : Type} [Fintype A] [AddCommGroup A] {s : ℕ}

def missing (f : Wrd A s → ℕ) := ∑ x, if f x = 0 then 1 else 0

def live (g : Wrd A s → ℕ) := ∑ y, if 0 < g y then 1 else 0

def keyX (f : Wrd A s → ℕ) (u : Fin (Fintype.card A ^ s)) : ℕ :=
  if f (Radix.all s u) = 0 then 0 else 1

def keyY (g : Wrd A s → ℕ) (v : Fin (Fintype.card A ^ s)) : ℕ :=
  if 0 < g (Radix.all s v) then 0 else 2

def gain (f g : Wrd A s → ℕ) := diff (keyX f) (keyY g) (Radix.all s) (Radix.all s)

def shift (f g : Wrd A s → ℕ) := pick true (gain f g)

def update (f g : Wrd A s → ℕ) (d : Wrd A s) : Wrd A s → ℕ := fun x => f x + g (x - d)

omit [AddCommGroup A] in
theorem key_iff (f g : Wrd A s → ℕ) (u v : Fin (Fintype.card A ^ s)) :
    keyX f u = keyY g v ↔ f (Radix.all s u) = 0 ∧ 0 < g (Radix.all s v) := by
  unfold keyX keyY
  split_ifs <;> simp_all

theorem gain_total (f g : Wrd A s → ℕ) :
    (∑ d, gain f g d) = missing f * live g := by
  unfold gain missing live
  rw [diff_sum, sum_mul, ← Equiv.sum_comp (Radix.all s)]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum, ← Equiv.sum_comp (Radix.all s)]
  refine sum_congr rfl fun v _ => ?_
  simp only [key_iff]
  split_ifs <;> simp_all

theorem gain_eq (f g : Wrd A s → ℕ) (d : Wrd A s) :
    gain f g d = ∑ x, if f x = 0 ∧ 0 < g (x-d) then 1 else 0 := by
  unfold gain diff
  rw [← Equiv.sum_comp (Radix.all s)]
  refine sum_congr rfl fun u _ => ?_
  simp_rw [key_iff]
  let x := Radix.all (A := A) s u
  rw [sum_eq_single ((Radix.all s).symm (x-d))]
  · simp [x]
  · intro v _ hne
    apply if_neg
    rintro ⟨_,h⟩
    apply hne
    apply (Equiv.eq_symm_apply _).mpr
    change Radix.all s v = Radix.all s u - d
    rw [← h]
    abel
  · simp

theorem missing_update (f g : Wrd A s → ℕ) (d : Wrd A s) :
    missing (update f g d) + gain f g d = missing f := by
  rw [gain_eq,missing,missing,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold update
  split_ifs <;> omega

def visit (g : Wrd A s → ℕ) : ℕ → Wrd A s → ℕ
  | 0 => 0
  | k+1 => update (visit g k) g (shift (visit g k) g)

theorem visit_le {g : Wrd A s → ℕ} {b : ℕ} (hg : ∀ x, g x ≤ b) (k : ℕ) (x : Wrd A s) :
    visit g k x ≤ k * b := by
  induction k with
  | zero => simp [visit]
  | succ k ih => rw [visit, Nat.succ_mul]; exact Nat.add_le_add ih (hg _)

theorem progress {g : Wrd A s → ℕ} {b : ℕ} (hd : Fintype.card A ^ s ≤ b * live g) (k : ℕ) :
    missing (visit g (k+1)) + gain (visit g k) g (shift (visit g k) g) = missing (visit g k) ∧
    missing (visit g k) ≤ b * gain (visit g k) g (shift (visit g k) g) := by
  refine ⟨missing_update _ _ _, ?_⟩
  have hp := pick_max (gain (visit g k) g)
  rw [gain_total] at hp
  have ha := Nat.mul_le_mul_right (gain (visit g k) g (shift (visit g k) g)) hd
  rw [mul_right_comm] at ha
  exact Nat.le_of_mul_le_mul_right (hp.trans ha) (Nat.pos_of_mul_pos_left (lt_of_lt_of_le
    (pow_pos Fintype.card_pos _) hd))

private theorem halving (u v : ℕ → ℕ) (b : ℕ)
    (h : ∀ k, u (k+1) + v k = u k ∧ u k ≤ b * v k) (k : ℕ) :
    2 * u (k+b) ≤ u k := by
  have aux (i : ℕ) : b * u (k+i) + i * u (k+i) ≤ b * u k := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨he,hv⟩ := h (k+i)
      have hle := Nat.mul_le_mul_left i (show u (k+i+1) ≤ u (k+i) by omega)
      have hmul := congrArg (b * ·) he
      rw [mul_add] at hmul
      rw [Nat.succ_mul, ← add_assoc k]
      omega
  by_cases hb : b = 0
  · have := (h k).2
    simp_all
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hb)
    rw [two_mul,mul_add]
    exact aux b

def rounds (A : Type) [Fintype A] (s b : ℕ) := (Fintype.card A * s + 1) * b

theorem cover {g : Wrd A s → ℕ} {b : ℕ} (hd : Fintype.card A ^ s ≤ b * live g)
    (x : Wrd A s) : 0 < visit g (rounds A s b) x := by
  let u (k : ℕ) := missing (visit g k)
  let v (k : ℕ) := gain (visit g k) g (shift (visit g k) g)
  have aux (i : ℕ) : 2^i * u (i*b) ≤ u 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul,pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ (halving u v b (progress hd) (i*b))).trans ih
  have hu : u 0 < 2^(Fintype.card A * s + 1) := by
    have he : u 0 = Fintype.card A ^ s := by simp [u,missing,visit,Wrd]
    rw [he]
    exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le s).trans_lt (by
      rw [← pow_mul]; exact Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _))
  by_contra! hx
  have hpos : 1 ≤ u (rounds A s b) := by
    unfold u missing
    simpa [Nat.eq_zero_of_le_zero hx] using single_le_sum
      (f := fun y => if visit g (rounds A s b) y = 0 then 1 else 0)
      (fun y _ => Nat.zero_le _) (mem_univ x)
  exact (hu.trans_le (Nat.le_mul_of_pos_right _ hpos)).not_ge (aux _)

end Boost.Offset.Translate
