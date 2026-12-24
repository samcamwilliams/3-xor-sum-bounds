/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Boost.Phase

namespace Up

def scale : ℕ := 10^420

structure FP where
  mant : ℕ
  expo : ℕ

def pack (a b e : ℕ) : FP :=
  let k := if 2 * scale * b ≤ a then 1 else 0
  let d := b * 2^k
  ⟨(a + d - 1) / d, e + k⟩

def mul (u v : FP) : FP :=
  pack (u.mant * v.mant) scale (u.expo + v.expo)

def run (u : FP) : ℕ → ℕ → FP
  | 0, _ => ⟨scale, 0⟩
  | fuel + 1, n =>
    let v := run u fuel (n / 2)
    let w := mul v v
    if n % 2 = 0 then w else mul w u

def base (x y : ℕ) : FP :=
  pack (x * 2^(y.log2 + 1) * scale) (y * 2^x.log2) 0

def accept (v : FP) (c f : ℕ) : Bool :=
  let e := v.expo + c
  (v.mant == 0) || (decide (v.mant ≤ 2 * scale) && decide (e + 1 ≤ f)) ||
    (decide (v.mant ≤ scale) && decide (e ≤ f))

def check (x y n a b : ℕ) : Bool :=
  accept (run (base x y) (n.log2 + 1) n) (x.log2 * n + a) ((y.log2 + 1) * n + b)

def FP.val (u : FP) : ℚ := (u.mant : ℚ) / scale * 2^u.expo

private theorem scale_pos : 0 < (scale : ℚ) := Nat.cast_pos.mpr (by decide +kernel)

private theorem val_nonneg (u : FP) : 0 ≤ u.val := by
  unfold FP.val
  positivity

private theorem round_ok (a d : ℕ) (hd : 0 < d) :
    (a : ℚ) ≤ ((↑((a + d - 1) / d : ℕ)) : ℚ) * d := by
  rw [← Nat.cast_mul, Nat.cast_le, Nat.mul_comm]
  have h := Nat.lt_mul_div_succ (a + d - 1) hd
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

private theorem pack_ok (a b e : ℕ) (hb : 0 < b) :
    (a : ℚ) / (b * (scale : ℚ)) * 2^e ≤ (pack a b e).val := by
  suffices ∀ k : ℕ, (a : ℚ) / (b * (scale : ℚ)) * 2^e ≤
      (FP.mk ((a + b * 2^k - 1) / (b * 2^k)) (e + k)).val from this _
  intro k
  have h := round_ok a (b * 2^k) (by positivity)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  have hs := scale_pos
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h
    (by positivity : 0 ≤ (b : ℚ) * scale)) (by positivity : 0 ≤ (2 : ℚ)^e)).trans_eq ?_
  simp only [FP.val, pow_add]
  field_simp

private theorem mul_ok (u v : FP) : u.val * v.val ≤ (mul u v).val := by
  refine le_trans (le_of_eq ?_) (pack_ok _ _ _ (Nat.cast_pos.mp scale_pos))
  rw [Nat.cast_mul, pow_add]
  unfold FP.val
  ring

private theorem run_ok (u : FP) (fuel n : ℕ) (hn : n < 2^fuel) :
    u.val^n ≤ (run u fuel n).val := by
  induction fuel generalizing n with
  | zero =>
    have hz : n = 0 := by simpa using hn
    simp [hz, run, FP.val, scale_pos.ne']
  | succ fuel ih =>
    rw [pow_succ] at hn
    have half := ih (n / 2) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hn)
    have hu := val_nonneg u
    have sq := (mul_self_le_mul_self (by positivity) half).trans (mul_ok _ _)
    rw [run]
    split
    · have eq : n = n / 2 + n / 2 := by omega
      conv => lhs; rw [eq, pow_add]
      exact sq
    · have eq : n = n / 2 + n / 2 + 1 := by omega
      conv => lhs; rw [eq, pow_succ, pow_add]
      exact (mul_le_mul_of_nonneg_right sq hu).trans (mul_ok _ _)

private theorem base_ok (x y : ℕ) (hy : 0 < y) :
    (x : ℚ) / y * 2^(y.log2 + 1) / 2^x.log2 ≤ (base x y).val := by
  refine le_trans (le_of_eq ?_) (pack_ok _ _ _ (by positivity))
  have hs := scale_pos
  push_cast
  field_simp

private theorem finish (v : FP) (c f : ℕ) (test : accept v c f = true) :
    v.val * 2^c ≤ 2^f := by
  simp only [accept, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at test
  rw [FP.val, mul_assoc, ← pow_add]
  rcases test with (hz | ⟨hm, he⟩) | ⟨hm, he⟩
  · rw [hz, Nat.cast_zero, zero_div, zero_mul]
    positivity
  · have h : (v.mant : ℚ) / scale ≤ 2 := (div_le_iff₀ scale_pos).mpr (by exact_mod_cast hm)
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by decide) he
  · have h : (v.mant : ℚ) / scale ≤ 1 := (div_le_iff₀ scale_pos).mpr (by
      rw [one_mul]; exact Nat.cast_le.mpr hm)
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    rw [one_mul]
    exact pow_le_pow_right₀ (by decide) he

theorem check_ok (x y n a b : ℕ) (test : check x y n a b = true) (hy : 0 < y) :
    ((x : ℚ) / y)^n * 2^a ≤ 2^b := by
  have h := (pow_le_pow_left₀ (by positivity) (base_ok x y hy) n).trans
    (run_ok _ (n.log2 + 1) _ Nat.lt_log2_self)
  have bound := finish (run (base x y) (n.log2 + 1) n) (x.log2 * n + a)
    ((y.log2 + 1) * n + b) test
  have result := (mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ (2 : ℚ)^(x.log2 * n + a))).trans bound
  rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add, div_mul_eq_mul_div,
    ← mul_assoc, div_le_iff₀ (by positivity)] at result
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℚ)^((y.log2 + 1) * n) * 2^(x.log2 * n))
  convert result using 1 <;> ring

end Up

def power (x y n m : ℕ) : Bool := Up.check x y n 0 m

def powerLower (x y n m : ℕ) : Bool := decide (0 < x) && Up.check y x n m 0

theorem power_ok (x y n m : ℕ) (test : power x y n m = true) (hy : 0 < y) :
    ((x : ℚ) / y)^n ≤ 2^m := by
  simpa using Up.check_ok x y n 0 m test hy

theorem powerLower_ok (x y n m : ℕ) (test : powerLower x y n m = true) (hy : 0 < y) :
    (2 : ℚ)^m ≤ ((x : ℚ) / y)^n := by
  simp only [powerLower, Bool.and_eq_true, decide_eq_true_eq] at test
  have hx := test.1
  have h := Up.check_ok y x n m 0 test.2 hx
  rw [← inv_div, inv_pow, inv_mul_le_iff₀ (by positivity), pow_zero, mul_one] at h
  exact h

end Boost.Phase
