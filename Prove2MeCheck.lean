/- Prove2Me campaign checks for the OPT_12 integer 3SUM (Z) proof. Apache-2.0.
After `lake build Submission`, run `lake env lean Prove2MeCheck.lean`.
Lifts `Race.bound` (40-digit Farey optimal fraction) to finite decimal
exponents matching the `3sum-exponent` campaign template on https://prove2.me:
  https://prove2.me/campaigns/3sum-exponent
Extends CheckMission.lean from ErdosMath-432 (Rasmus Østergaard) and upstream
sources (Jerry Jiaheng Chen, Luka Spinoti, Tao He, Max Petersen, Yilin Liu, OpenAI).
See LICENSE, LICENSE-3SUM, and NOTICE for full Apache-2.0 attribution. -/
import Submission
set_option autoImplicit false
set_option relaxedAutoImplicit false
open EndStatement

private theorem liftTime (r q : Rat)
    (h : r.num.toNat * q.den ≤ q.num.toNat * r.den)
    (source : ThreeSum.SolvedInTime r) : ThreeSum.SolvedInTime q := by
  intro κ
  obtain ⟨P, b, T, ⟨K, hK⟩, correct⟩ := source κ
  refine ⟨P, b, T, ⟨K ^ q.den, ?_⟩, correct⟩
  intro n hn
  have hd : r.den ≠ 0 := Nat.ne_of_gt r.den_pos
  apply (Nat.pow_le_pow_iff_left hd).mp
  rw [← Nat.pow_mul, Nat.mul_comm q.den r.den, Nat.pow_mul, Nat.mul_pow]
  apply Nat.le_trans (Nat.pow_le_pow_left (hK n hn) q.den)
  rw [Nat.mul_pow, ← Nat.pow_mul n, ← Nat.pow_mul n]
  exact Nat.mul_le_mul (Nat.le_self_pow hd _) (Nat.pow_le_pow_right (by omega) h)

/-- Clean 10-decimal target strictly above `Race.bound`, beating Prove2Me's
current 15-cone leader (`1.818989606560323404`) by `1.160323404e-9`. -/
theorem TrulySubquadratic3SUM.opt12_6054 :
    EndStatement.ThreeSum.SolvedInTime 1.8189896054 :=
  liftTime _ _ (by decide +kernel) Race.bound

/-- Tight 19-decimal target strictly above `Race.bound`. -/
theorem TrulySubquadratic3SUM.opt12_6053999999991 :
    EndStatement.ThreeSum.SolvedInTime 1.8189896053999999991 :=
  liftTime _ _ (by decide +kernel) Race.bound

#print axioms TrulySubquadratic3SUM.opt12_6054
#print axioms TrulySubquadratic3SUM.opt12_6053999999991
