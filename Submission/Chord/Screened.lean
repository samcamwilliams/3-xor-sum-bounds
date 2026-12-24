/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Measure

noncomputable section
namespace Boost.Chord

private theorem cube_bound {c d x : ℝ} (hc : 0 < c) (hx : 0 ≤ x)
    (h : 2*x < 3*c*d-c^3) : x^2 < d^3 := by
  have hd : c^2 ≤ 3*d := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [h, hx]
  have hfactor : 0 ≤ 4*d-c^2 := by linarith only [hd, sq_nonneg c]
  have hs := mul_pos (sub_pos.mpr h) (show 0 < 3*c*d-c^3+2*x by linarith only [h, hx])
  linarith only [hs, mul_nonneg (sq_nonneg (d-c^2)) hfactor]

set_option maxHeartbeats 1000000 in
theorem screened : Screened := by
  intro D S c H b E v C y w hc hH hC hCH hy hyv hP hs
  obtain ⟨hslope, hbase⟩ := hs
  have hpos := add_pos_of_pos_of_nonneg hbase (mul_nonneg hslope (sub_nonneg.mpr hP))
  have hbound : H*(v-w.K*E)*(S.eval (w.P-v) E b)^2 < 3*c*D.eval (w.P-v) E b-c^3 := by
    apply sub_pos.mp
    refine lt_of_lt_of_eq hpos ?_
    unfold Trend.eval
    ring
  apply cube_bound hc (by positivity)
  refine lt_of_le_of_lt ?_ hbound
  calc
    _ = 6*Real.pi*C*y*(S.eval (w.P-v) E b)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hCH hyv hy hH.le) (sq_nonneg _)

set_option maxHeartbeats 4000000 in
theorem shifts : Shifts := by
  intro r a l m y h
  dsimp only [discr, det3, gradD, moveD, cofDot, gradS, moveS, halfS, cofDiag, cofOff,
    Triple.dot, Triple.add, Triple.sub, Triple.nbr, Triple.half, Triple.twice, Triple.third,
    Triple.cross, Triple.hadamard, Triple.polar]
  constructor <;> ring

end Boost.Chord
