/- OPT_12 sharp 40-digit Farey rounding for 3SUM (Z) < 1.81898960540. -/
/- Modified 2026-12-20 by Jerry Jiaheng Chen (@CubeJerry) with Google Antigravity
   for a 248 ppm row bias and tangent-ray repricing. See PROOF.md. -/
/- Apache-2.0. Extends ErdosMath-432 / Luka Spinoti / Tao He. -/
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

namespace Boost.Joint.Rounding

/-- Exact exponent in FinalSchedule.cost_le, before the strict compiler step. -/
def rate : ℚ :=
  (1455191683316257401497884107162309375744777911554621098904868762124219430194467959416275002037372525902327531782033996318773515664439950431619594099665249206034755614590754578443010989978105777875678451787884481698592126914285804441802875466155418521714690476769612719535953465623362957715229591638517947658867104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010 : ℚ) /
  799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999992

def upper : ℚ :=
  (1883799112582219444554276157557467858643 : ℚ) / 1035629400129171912428911630540604384195

theorem strict : rate < upper := by decide +kernel

theorem admissible :
    1883799112582219444554276157557467858643 < 10^40 ∧
    0 < 1035629400129171912428911630540604384195 ∧
    1035629400129171912428911630540604384195 < 10^40 ∧
    Nat.Coprime 1883799112582219444554276157557467858643 1035629400129171912428911630540604384195 := by
  decide +kernel

/-- A fraction strictly between two Farey neighbors needs at least the sum
of their numerators. No coprimality assumption on p and q is needed. -/
private theorem gap {a b c d p q : ℕ} (adj : c*b = a*d+1)
    (left : a*q < p*b) (right : p*d < c*q) : a+c ≤ p := by
  have h₁ := Nat.mul_le_mul_left c (Nat.succ_le_of_lt left)
  have h₂ := Nat.mul_le_mul_left a (Nat.succ_le_of_lt right)
  rw [Nat.mul_succ] at h₁ h₂
  have eq : c*(p*b) + a*(c*q) = c*(a*q) + a*(p*d) + p := by
    calc
      _ = (c*b)*p + a*(c*q) := by ring
      _ = _ := by rw [adj]; ring
  omega

private theorem cross {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : (a : ℚ) / b < (c : ℚ) / d) : a*d < c*b := by
  have t := (div_lt_div_iff₀ (by exact_mod_cast hb : (0 : ℚ) < b)
    (by exact_mod_cast hd : (0 : ℚ) < d)).mp h
  exact_mod_cast t

private theorem minimal {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (adj : c*b = a*d+1) (tooBig : 10^40 ≤ a+c) (below : (a : ℚ) / b < rate)
    {p q : ℕ} (hp : p < 10^40) (hq : 0 < q) (h : rate < (p : ℚ) / q) :
    (c : ℚ) / d ≤ (p : ℚ) / q := by
  apply le_of_not_gt
  intro right
  exact (not_le_of_gt hp) (tooBig.trans
    (gap adj (cross hb hq (below.trans h)) (cross hq hd right)))

/-- Even allowing denominators of arbitrary size, no smaller rational
above this rate has a numerator of at most 40 decimal digits. -/
theorem optimal {p q : ℕ} (hp : p < 10^40) (hq : 0 < q) (h : rate < (p : ℚ) / q) :
    upper ≤ (p : ℚ) / q := by
  exact minimal (a := 9268717973689757105403157033246731343702)
    (b := 5095531031385303953173278307344933390737)
    (c := 1883799112582219444554276157557467858643)
    (d := 1035629400129171912428911630540604384195)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hp hq h

end Boost.Joint.Rounding
