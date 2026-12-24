/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Phase.Budget

noncomputable section
open scoped Classical
namespace Boost.Phase
open Mid (Bits)

variable {m f n L R U V cap h : ℕ}

private lemma scaleTail (large : 2^(h+20)*(R+1)^2 ≤ n) {a c : ℚ} (hc : 0 ≤ c)
    (tail : a * (n:ℚ)^2 ≤ c * (n * (R:ℚ)^2)) : a * 2^(h+20) ≤ c := by
  have hn : 0 < n := lt_of_lt_of_le (by positivity) large
  have bound : (2:ℚ)^(h+20) * R^2 ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_left (2^(h+20))
      (Nat.pow_le_pow_left (Nat.le_succ R) 2)).trans large
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℚ)^2 by positivity)
  calc
    _ = a * (n:ℚ)^2 * 2^(h+20) := by ring
    _ ≤ c * (n * (R:ℚ)^2) * 2^(h+20) := mul_le_mul_of_nonneg_right tail (by positivity)
    _ = c * n * (2^(h+20) * (R:ℚ)^2) := by ring
    _ ≤ c * n * n := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by ring

private lemma retainLe (X : Fin m → Fin n) (u : Code) (x : Bits m)
    (nn : 0 ≤ prob X u.law x) : retain X u L U V cap x ≤ prob X u.law x := by
  unfold retain
  split
  · exact le_rfl
  · exact nn

private lemma trimDeviation {cost count : ℕ} {mu nu : ℚ}
    (lo : ((U*L+2*n:ℕ):ℚ) ≤ mu) (part : ((V*L+2*n:ℕ):ℚ) ≤ nu)
    (hi : mu + n ≤ (cap:ℚ))
    (bad : ¬(U*L+n ≤ cost ∧ V*L+n ≤ count ∧ cost ≤ cap)) :
    (n:ℚ)^2 ≤ (cost - mu)^2 + (count - nu)^2 := by
  push_cast at lo part
  by_cases hc : U*L+n ≤ cost
  · by_cases hd : V*L+n ≤ count
    · have hcap : (cap:ℚ) < cost := by exact_mod_cast lt_of_not_ge (fun he => bad ⟨hc,hd,he⟩)
      exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity) (by linarith) 2) (sq_nonneg _)
    · have hcount : (count:ℚ) < (V:ℚ)*L+n := by exact_mod_cast lt_of_not_ge hd
      rw [← neg_sq ((count:ℚ) - nu)]
      exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  · have hcost : (cost:ℚ) < (U:ℚ)*L+n := by exact_mod_cast lt_of_not_ge hc
    rw [← neg_sq ((cost:ℚ) - mu)]
    exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity) (by linarith) 2) (sq_nonneg _)

private lemma retainMass (mass : ProductMass) (tight : Tight) (X : Fin m → Fin n)
    (u : Code) (large : 2^(h+20)*(R+1)^2 ≤ n) (room : Room X u L R U V cap) :
    7/8 ≤ ∑ x, retain X u L U V cap x ∧ (∑ x, retain X u L U V cap x) ≤ 1 := by
  have fair := fun i => (room.code i).fair
  obtain ⟨nn, total, _⟩ := mass X u.law fair
  have low : (∑ x, retain X u L U V cap x) ≤ 1 :=
    (Finset.sum_le_sum (fun x _ => retainLe X u x (nn x))).trans_eq total
  refine ⟨?_,low⟩
  have tail : (1 - ∑ x, retain X u L U V cap x) * 2^(h+20) ≤ 2 := by
    apply scaleTail large (by norm_num)
    rw [← total, ← Finset.sum_sub_distrib, Finset.sum_mul, two_mul]
    refine le_trans ?_ (add_le_add (tight X u.law u.bits R fair (fun i => (room.code i).max))
      (tight X u.law u.cnt R fair (fun i => (room.code i).bound)))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_add]
    unfold retain
    split
    · rw [sub_self, zero_mul]
      exact mul_nonneg (nn x) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    · rename_i bad
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (trimDeviation room.whole room.part room.upper bad) (nn x)
  have hp : (16:ℚ) ≤ 2^(h+20) := by
    calc
      _ = (2:ℚ)^4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith only [tail, mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr low)]

private def badMass (wy : Bits f → ℚ) (ok : Bits m → Bits f → Prop) (x : Bits m) :=
  ∑ y, if ok x y then 0 else wy y

private lemma jointTail (mass : ProductMass) (pair : TightPair)
    (X : Fin m → Fin n) (Y : Fin f → Fin n) (u v : Law) (b : PairCost)
    (wx : Bits m → ℚ) (wy : Bits f → ℚ) {lim : ℕ}
    (large : 2^(h+20)*(R+1)^2 ≤ n)
    (fx : ∀ i, Fair u (size X i)) (fy : ∀ i, Fair v (size Y i))
    (bound : ∀ i j k, j ≤ size X i → k ≤ size Y i → b (size X i) (size Y i) j k ≤ R)
    (upper : (∑ i, joint u v b (size X i) (size Y i)) + n ≤ (lim:ℚ))
    (lx : ∀ x, wx x ≤ prob X u x) (ly : ∀ y, wy y ≤ prob Y v y) (ny : ∀ y, 0 ≤ wy y) :
    (∑ x, wx x * badMass wy (fun x y => sumCost X Y b x y ≤ lim) x) * 2^(h+20) ≤ 1 := by
  have px := (mass X u fx).1
  have py := (mass Y v fy).1
  apply scaleTail large (by norm_num)
  rw [one_mul, Finset.sum_mul]
  refine le_trans ?_ (pair X Y u v b R fx fy bound)
  apply Finset.sum_le_sum
  intro x _
  unfold badMass
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro y _
  split
  · rw [mul_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (px x) (py y)) (sq_nonneg _)
  · rename_i bad
    have hcost : (lim:ℚ) < sumCost X Y b x y := by exact_mod_cast lt_of_not_ge bad
    exact mul_le_mul (mul_le_mul (lx x) (ly y) (ny y) (px x))
      (pow_le_pow_left₀ (by positivity) (by linarith only [upper,hcost]) 2)
      (sq_nonneg _) (mul_nonneg (px x) (py y))

private lemma finDecEq (k : ℕ) : (fun a b : Fin k => Classical.propDecidable (a = b)) =
    (inferInstance : DecidableEq (Fin k)) := Subsingleton.elim _ _

private lemma sufficientOfMass (X : Fin m → Fin n) (w : Bits m → ℚ) (s : Supply X w U V)
    (high : 1 ≤ 2 * ∑ x, w x) (low : (∑ x, w x) ≤ 1) : Sufficient X w U V := by
  refine ⟨s, ?_, ?_⟩
  · rw [finDecEq m]
    exact high
  · rw [finDecEq m]
    exact low

private lemma prune (X : Fin m → Fin n) (wx : Bits m → ℚ) (wy : Bits f → ℚ)
    (ok : Bits m → Bits f → Prop) (s : Supply X wx U V) (ny : ∀ y, 0 ≤ wy y)
    (high : 7/8 ≤ ∑ x, wx x) (low : (∑ x, wx x) ≤ 1)
    (tail : (∑ x, wx x * badMass wy ok x) * 2^(h+20) ≤ 1) :
    ∃ w, Sufficient X w U V ∧ Masked wy h (fun i : {x // 0 < w x} => ok i.val) := by
  let w := fun x => if badMass wy ok x * 2^(h+10) ≤ 1 then wx x else 0
  have le : ∀ x, w x ≤ wx x := by
    intro x
    unfold w
    split
    · exact le_rfl
    · exact s.nn x
  have supply : Supply X w U V := by
    constructor
    · intro x
      unfold w
      split
      · exact s.nn x
      · exact le_rfl
    · intro x
      exact (mul_le_mul_of_nonneg_right (le x) (by positivity)).trans (s.small x)
    · intro c
      refine le_trans (mul_le_mul_of_nonneg_right (Finset.sum_le_sum ?_) (by positivity)) (s.fiber c)
      intro x _
      split
      · exact le x
      · exact le_rfl
  have loss : (∑ x, wx x) - (∑ x, w x) ≤ (∑ x, wx x * badMass wy ok x) * 2^(h+10) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    unfold w
    split
    · rw [sub_self]
      have nn : 0 ≤ badMass wy ok x := by
        apply Finset.sum_nonneg
        intro y _
        split
        · exact le_rfl
        · exact ny y
      exact mul_nonneg (mul_nonneg (s.nn x) nn) (by positivity)
    · rename_i bad
      rw [sub_zero, mul_assoc]
      exact le_mul_of_one_le_right (s.nn x) (le_of_not_ge bad)
  refine ⟨w, sufficientOfMass X w supply ?_ ((Finset.sum_le_sum (fun x _ => le x)).trans low), ?_⟩
  · rw [show h+20 = h+10+10 by omega, pow_add (2:ℚ) (h+10) 10, ← mul_assoc] at tail
    linarith only [high, loss, tail]
  · intro i
    rw [finDecEq f]
    change badMass wy ok i.val * 2^(h+10) ≤ 1
    by_contra bad
    have pos := i.property
    simp [w,bad] at pos

theorem typical : Typical := by
  intro mass tight pair counted m f n L R U U' V cap cap' lim h X Y u v b hL large rx ry bound upper
  have sx := (counted (U := U) (V := V) (cap := cap) mass X u rx.code hL).1
  have sy := (counted (U := U') (V := V) (cap := cap') mass Y v ry.code hL).1
  obtain ⟨hx,lx⟩ := retainMass mass tight X u large rx
  obtain ⟨hy,ly⟩ := retainMass mass tight Y v large ry
  have fx := fun i => (rx.code i).fair
  have fy := fun i => (ry.code i).fair
  have tail := jointTail mass pair X Y u.law v.law b (retain X u L U V cap)
    (retain Y v L U' V cap') large fx fy bound upper
    (fun x => retainLe X u x ((mass X u.law fx).1 x))
    (fun y => retainLe Y v y ((mass Y v.law fy).1 y)) sy.nn
  obtain ⟨w, suff, mask⟩ := prune X _ _ _ sx sy.nn hx lx tail
  refine ⟨w, retain Y v L U' V cap', suff, sufficientOfMass Y _ sy (by linarith only [hy]) ly, ?_, mask⟩
  intro y pos
  unfold retain at pos
  split at pos
  · rename_i good
    exact good.2.2
  · exact (lt_irrefl _ pos).elim

end Boost.Phase
