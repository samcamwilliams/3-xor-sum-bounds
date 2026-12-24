/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Boxes

namespace Boost.Chord

private theorem scaleIntPos : 0 < scale := by decide

private theorem scaleRealPos : 0 < (scale : ℝ) := Int.cast_pos.mpr scaleIntPos

private theorem roundLower {num den bound : ℤ} (hd : 0 < den) (hb : bound ≤ num / den) :
    (bound : ℝ) * den ≤ num := by
  rw [← Int.cast_mul, Int.cast_le]
  exact (mul_le_mul_of_nonneg_right hb hd.le).trans (Int.ediv_mul_le num hd.ne')

private theorem roundUpper {num den bound : ℤ} (hd : 0 < den) (hb : num / den ≤ bound) :
    (num : ℝ) ≤ ((bound + 1 : ℤ) : ℝ) * den := by
  rw [← Int.cast_mul, Int.cast_le]
  exact (Int.lt_ediv_add_one_mul_self num hd).le.trans
    (mul_le_mul_of_nonneg_right (add_le_add_left hb _) hd.le)

private theorem mulRange (factor : ℝ) {lo mid hi : ℝ} (hm : lo ≤ mid ∧ mid ≤ hi) :
    min (factor * lo) (factor * hi) ≤ factor * mid ∧
      factor * mid ≤ max (factor * lo) (factor * hi) := by
  rcases le_total 0 factor with hp | hn
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hm.1 hp),
      (mul_le_mul_of_nonneg_left hm.2 hp).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hm.2 hn),
      (mul_le_mul_of_nonpos_left hm.1 hn).trans (le_max_left _ _)⟩

private theorem mulMem {a b : Box} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a * b).mem (x * y) := by
  intro hok
  change (a.ok && b.ok) = true at hok
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hok
  have left := mulRange a.l (hy hb)
  have right := mulRange a.r (hy hb)
  have mid := mulRange (y * scale) (hx ha)
  rw [mul_comm (y * scale) (a.l : ℝ), mul_comm (y * scale) (a.r : ℝ),
    mul_comm (y * scale) (x * scale)] at mid
  have low := (min_le_min left.1 right.1).trans mid.1
  have high := mid.2.trans (max_le_max left.2 right.2)
  rw [mul_mul_mul_comm x _ y _, ← mul_assoc] at low high
  constructor
  · apply le_of_mul_le_mul_right _ scaleRealPos
    refine (roundLower scaleIntPos (le_refl _)).trans ?_
    simpa only [Int.cast_min, Int.cast_mul] using low
  · apply le_of_mul_le_mul_right _ scaleRealPos
    let u := max (max (a.l*b.l) (a.l*b.r)) (max (a.r*b.l) (a.r*b.r))
    have hu := neg_le_neg (roundLower (num := -u) scaleIntPos (le_refl _))
    rw [Int.cast_neg, neg_neg, ← neg_mul, ← Int.cast_neg] at hu
    refine le_trans ?_ hu
    unfold u
    simpa only [Int.cast_max, Int.cast_mul] using high

private theorem divMem {a b : Box} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a / b).mem (x / y) := by
  intro hok
  change (a.ok && b.ok && decide (0 < b.l)) = true at hok
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at hok
  obtain ⟨⟨ha, hb⟩, hl⟩ := hok
  have bx := hx ha
  have by' := hy hb
  have hys := (Int.cast_pos.mpr hl).trans_le by'.1
  have hr : 0 < b.r := Int.cast_pos.mp (hys.trans_le by'.2)
  have yp := pos_of_mul_pos_left hys scaleRealPos.le
  have cancel : x / y * scale * (y * scale) = x * scale * scale := by
    rw [mul_mul_mul_comm, div_mul_cancel₀ x yp.ne', mul_assoc]
  constructor
  · apply le_of_mul_le_mul_right _ hys
    rw [cancel]
    refine (mulRange ((a / b).l : ℝ) by').2.trans (le_trans ?_
      (mul_le_mul_of_nonneg_right bx.1 scaleRealPos.le))
    rw [← Int.cast_mul a.l scale]
    exact max_le (roundLower hl (min_le_left _ _)) (roundLower hr (min_le_right _ _))
  · apply le_of_mul_le_mul_right _ hys
    rw [cancel]
    refine (mul_le_mul_of_nonneg_right bx.2 scaleRealPos.le).trans
      (le_trans ?_ (mulRange ((a / b).r : ℝ) by').1)
    rw [← Int.cast_mul]
    exact le_min (roundUpper hl (le_max_left _ _)) (roundUpper hr (le_max_right _ _))

theorem boxSound : BoxSound := by
  refine ⟨?_, ?_, ?_, mulMem, divMem, ?_, ?_, ?_, ?_, ?_⟩
  · intro num
    simp [point, Box.mem]
  · intro a b x y hx hy hok
    change (a.ok && b.ok) = true at hok
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hok
    change ((a.l + b.l : ℤ) : ℝ) ≤ (x + y) * scale ∧ (x + y) * scale ≤ ((a.r + b.r : ℤ) : ℝ)
    rw [Int.cast_add, Int.cast_add, add_mul]
    exact ⟨add_le_add (hx ha).1 (hy hb).1, add_le_add (hx ha).2 (hy hb).2⟩
  · intro a b x y hx hy hok
    change (a.ok && b.ok) = true at hok
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hok
    change ((a.l - b.r : ℤ) : ℝ) ≤ (x - y) * scale ∧ (x - y) * scale ≤ ((a.r - b.l : ℤ) : ℝ)
    rw [Int.cast_sub, Int.cast_sub, sub_mul]
    exact ⟨sub_le_sub (hx ha).1 (hy hb).2, sub_le_sub (hx ha).2 (hy hb).1⟩
  · intro a b x y hx hy hok
    change (a.ok && b.ok) = true at hok
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hok
    change ((min a.l b.l : ℤ) : ℝ) ≤ min x y * scale ∧ min x y * scale ≤ ((min a.r b.r : ℤ) : ℝ)
    rw [Int.cast_min, Int.cast_min, min_mul_of_nonneg _ _ scaleRealPos.le]
    exact ⟨min_le_min (hx ha).1 (hy hb).1, min_le_min (hx ha).2 (hy hb).2⟩
  · intro a b x y hx hy hok
    change (a.ok && b.ok) = true at hok
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hok
    change ((max a.l b.l : ℤ) : ℝ) ≤ max x y * scale ∧ max x y * scale ≤ ((max a.r b.r : ℤ) : ℝ)
    rw [Int.cast_max, Int.cast_max, max_mul_of_nonneg _ _ scaleRealPos.le]
    exact ⟨max_le_max (hx ha).1 (hy hb).1, max_le_max (hx ha).2 (hy hb).2⟩
  · intro a b x y z hx hy hxz hzy hok
    simp only [hull, Bool.and_eq_true_iff, Int.cast_min, Int.cast_max] at hok ⊢
    exact ⟨(min_le_left _ _).trans ((hx hok.1).1.trans
      (mul_le_mul_of_nonneg_right hxz scaleRealPos.le)),
      (mul_le_mul_of_nonneg_right hzy scaleRealPos.le).trans
        ((hy hok.2).2.trans (le_max_right _ _))⟩
  · intro a x hx hpos
    simp only [Box.pos, Bool.and_eq_true_iff, decide_eq_true_eq] at hpos
    exact pos_of_mul_pos_left ((Int.cast_pos.mpr hpos.2).trans_le (hx hpos.1).1) scaleRealPos.le
  · intro a x hx hnn
    simp only [Box.nn, Bool.and_eq_true_iff, decide_eq_true_eq] at hnn
    exact nonneg_of_mul_nonneg_left ((Int.cast_nonneg hnn.2).trans (hx hnn.1).1) scaleRealPos

end Boost.Chord
