/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Frame
import Submission.Chord.Lift
import Submission.Chord.Moments
import Submission.Chord.Support

noncomputable section
open MeasureTheory OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open scoped Classical Matrix RealInnerProductSpace

namespace Boost.Chord

private lemma clear {D m S H P I v : ℝ} (hd : 0 < D) (hm : 0 < m) (hh : 0 < H)
    (hp : 0 < P) (he : m = S / D) (hi : 1 / (12*m^2) ≤ Real.sqrt D * P * H * I)
    (hv : 4 * I ≤ Real.pi * v) :
    D^3 ≤ (3 * Real.pi * H * P * v * S^2)^2 := by
  have h₁ : 1 ≤ Real.sqrt D * P * H * I * (12*m^2) := (div_le_iff₀ (by positivity)).mp hi
  have h₂ := mul_le_mul_of_nonneg_left hv (show 0 ≤ 3 * Real.sqrt D * P * H * m^2 by positivity)
  have h₃ : 1 ≤ Real.sqrt D * (3 * Real.pi * H * P * v * m^2) := by
    linarith only [h₁,h₂]
  have h₄ := pow_le_pow_left₀ (by norm_num) h₃ 2
  rw [one_pow,mul_pow,Real.sq_sqrt hd.le,he] at h₄
  field_simp at h₄
  linarith only [h₄]

private lemma regular (a b c : E) (hd : 0 < (gram a b c).det)
    (hp : ∃ μ, Calibrated μ ∧ (∫ x, four a b c x ∂μ) ≤ 1) :
    test (gram a b c) (2 - (dist b c + dist c a + dist a b)) := by
  intro h hh
  obtain ⟨hi,he⟩ := lift_integral a b c h hh hd
  have gs : (gram a b c).PosSemidef := Matrix.posSemidef_gram ℝ ![a,b,c]
  have hm := moment_pos (gs.posDef_iff_det_ne_zero.mpr hd.ne').inv hh
  have hI := moments _ hi hm
  rw [he] at hI
  refine clear hd hm (Finset.sum_pos (fun i _ => hh i) Finset.univ_nonempty)
    (Finset.prod_pos (fun i _ => hh i)) (moment_formula _ h) hI ?_
  have hf := mul_le_mul_of_nonneg_left (frame_price a b c 1 hp) Real.pi_pos.le
  field_simp at hf
  linarith only [hf]

theorem fan (axes : Axes) : Fan := by
  intro X inst P h T o z a b c t ht hu ho hab ha hb hc hd hp
  by_cases q : 0 < (data o a b c).det
  · obtain ⟨f,n,A,B,C,hf,hA,hB,hC,rfl,rfl,rfl,rfl⟩ := axes h T o z a b c t ht hu ho hab ha hb hc hd q
    have hn : 0 ≤ ⟪n,(0 : E)⟫ := by simp
    have eq : data (f 0) (f A) (f B) (f C) = gram A B C := by
      rw [gram_eq,data,data,hf _ _ hn hA,hf _ _ hn hB,hf _ _ hn hC,hf _ _ hB hC,
        hf _ _ hC hA,hf _ _ hA hB]
    rw [eq] at q ⊢
    rw [hf _ _ hB hC,hf _ _ hC hA,hf _ _ hA hB]
    obtain ⟨μ,hm,ht⟩ := support P f n hf A B C hA hB hC
    exact regular A B C q ⟨μ,hm,ht.trans hp⟩
  intro h hh
  exact (show (data o a b c).det ^ 3 ≤ 0 by
    rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.mp q)).trans (sq_nonneg _)

end Boost.Chord
