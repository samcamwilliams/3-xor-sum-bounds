/- Prove2Me campaign checks for the ds17 integer 3SUM (Z) proof (w14/fine_w17ext). Apache-2.0.
After `lake build Submission`, run `lake env lean Prove2MeCheck.lean`.
Lifts `Race.bound` (40-digit Farey optimal fraction) to finite decimal
exponents matching the `3sum-exponent` campaign template on https://prove2.me:
  https://prove2.me/campaigns/3sum-exponent
Extends OPT_12 (#433), CheckMission.lean from ErdosMath-432 (Rasmus Østergaard), and upstream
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

/-- Tight 16-decimal target strictly above `Race.bound`, beating Prove2Me's
current OPT_12 leader (`1.8189896054`) by `1.2546782e-9`. -/
theorem TrulySubquadratic3SUM.ds17_6041453218 :
    EndStatement.ThreeSum.SolvedInTime 1.8189896041453218 :=
  liftTime _ _ (by decide +kernel) Race.bound

/-- Clean 10-decimal target strictly above `Race.bound`. -/
theorem TrulySubquadratic3SUM.ds17_6042 :
    EndStatement.ThreeSum.SolvedInTime 1.8189896042 :=
  liftTime _ _ (by decide +kernel) Race.bound

#print axioms TrulySubquadratic3SUM.ds17_6041453218
#print axioms TrulySubquadratic3SUM.ds17_6042
