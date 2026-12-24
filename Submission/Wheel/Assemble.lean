/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Wheel.Site
import Submission.Wheel.Random

noncomputable section
open scoped Classical
open Fintype (card)
open Finset
namespace Boost.Wheel.Sites.Site

variable {h t a : ℕ} (S : Site)

def split (hh : h = t+a) : Septs h ≃+ Septs t × Septs a where
  toEquiv := ((finSumFinEquiv.trans (finCongr hh.symm)).symm.arrowCongr
    (Equiv.refl (ZMod 7))).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  map_add' _ _ := rfl

variable (E : Septs h ≃+ Septs t × Septs a) (R : Septs t → S.F)

def expense (d : Septs h) (x : S.H) : ℚ :=
  ∑ i : Septs t, S.cost (R i) (R ((E d).1 + i)) x

theorem frames_bound : ∃ R : Septs t → S.F,
    (∑ i, ∑ j, S.mean (R i) (R j)) ≤
      (7:ℚ)^t * (S.diag + (7:ℚ)^t * S.mix) := by
  obtain ⟨R,hR⟩ := random_frames (fun (_ _ : Septs t) => S.mean)
  refine ⟨R,hR.trans ?_⟩
  calc
    _ ≤ ∑ i : Septs t, ∑ j : Septs t, ((if i = j then S.diag else 0) + S.mix) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases hij : i = j
      · rw [if_pos hij, if_pos hij]; exact le_add_of_nonneg_right S.mix_nn
      · rw [if_neg hij, if_neg hij, zero_add]; exact le_rfl
    _ = _ := by simp [sum_add_distrib, mul_add]

theorem sum_expense :
    (∑ d, (∑ x, S.expense E R d x) / (card S.H : ℚ)) =
      (7:ℚ)^a * (∑ i, ∑ j, S.mean (R i) (R j)) := by
  calc
    _ = ∑ d : Septs h, ∑ i, S.mean (R i) (R ((E d).1 + i)) := by
      apply sum_congr rfl
      intro d _
      unfold expense mean
      rw [sum_comm, sum_div]
    _ = ∑ k : Septs t × Septs a, ∑ i, S.mean (R i) (R (k.1 + i)) :=
      Fintype.sum_equiv E.toEquiv _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [sum_const, card_univ, septs_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        ← mul_sum]
      rw [sum_comm]
      congr 1
      exact sum_congr rfl fun i _ => Fintype.sum_equiv (Equiv.addRight i) _ _ (fun _ => rfl)

end Boost.Wheel.Sites.Site
