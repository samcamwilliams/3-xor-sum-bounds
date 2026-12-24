/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.ExceptLists
import Submission.Offset.ShiftDiff

noncomputable section
open scoped Classical
namespace Boost.Offset
open Boost.Offset.Except Finset

variable {K H E C : Type} {L s m : ℕ} [Fintype K] [Fintype H] [Fintype E]
  [AddCommGroup K] [AddCommGroup H] [AddCommGroup C]
  (cap : ℕ) (w : Fin L → K × H) (P : Plan (K × H) L m s)
  (D : Job (K × H) E C s) (a b : Wrd (K × H) s)

theorem planDuels_left (i j : Fin m) : (planDuels cap w P D a b i j).a ≤
    (Fintype.card K * Fintype.card H * 2^cap * Fintype.card E)^s := by
  let U := sectionMask cap P i j
  change width (qSets U) ((K × H) × E) ≤ _
  have h : (∏ t, (qSets U t).card) ≤ (2^cap)^s := by
    simpa only [card_univ,Fintype.card_fin] using
      prod_le_pow_card univ (fun t => (qSets U t).card) (2^cap) (fun t _ => by
        rw [qSets,cubes_card]
        exact Nat.pow_le_pow_right (by decide) (by unfold U sectionMask; rw [slice_card]; omega))
  unfold width
  refine (Nat.mul_le_mul_right _ h).trans ?_
  simp only [Fintype.card_prod,mul_pow]
  exact le_of_eq (by ring)

theorem planDuels_right (i j : Fin m) : (planDuels cap w P D a b i j).b =
    (∏ t, miss cap (P.masks i t) (P.masks j t)) * (Fintype.card K * Fintype.card E)^s := by
  change width (vSets K (sectionMask cap P i j)) E = _
  simp only [width,vSets,card_product,card_univ,cubes_card,card_compl,Fintype.card_fin,
    sectionMask,slice_card,miss,prod_mul_distrib,prod_const,mul_pow]
  ring

theorem planDuels_work : duelWork (planDuels cap w P D a b) ≤
    m*m*(Fintype.card K * Fintype.card H * 2^cap * Fintype.card E)^s +
      load cap P.masks * (Fintype.card K * Fintype.card E)^s := by
  let A := (Fintype.card K * Fintype.card H * 2^cap * Fintype.card E)^s
  have hm : m*m*A = ∑ _ : Fin m, ∑ _ : Fin m, A := by simp [mul_assoc]
  rw [hm,load,sum_mul,← sum_add_distrib,duelWork,offSum]
  apply sum_le_sum; intro i _
  rw [sum_mul,← sum_add_distrib]
  apply sum_le_sum; intro j _
  split_ifs with h
  · exact Nat.zero_le _
  · rw [Duel.work,planDuels_right]
    exact Nat.add_le_add_right (planDuels_left ..) _

variable [Fintype C]

theorem planDuels_total (i j : Fin m) : (∑ z, (planDuels cap w P D a b i j).hist z) =
    (Fintype.card K * 2^L * Fintype.card E)^s := by
  rw [Duel.hist,diff_sum]
  refine (sync_sum (E := E) w (sectionMask cap P i j) (fun _ _ _ _ => 1)).trans ?_
  simp [Wrd,Cube,mul_pow,mul_comm]

theorem planDuels_mass : duelMass (planDuels cap w P D a b) ≤
    m*m*(Fintype.card K * 2^L * Fintype.card E)^s := by
  let A := (Fintype.card K * 2^L * Fintype.card E)^s
  have hm : m*m*A = ∑ _ : Fin m, ∑ _ : Fin m, A := by simp [mul_assoc]
  rw [hm,duelMass,offSum]
  apply sum_le_sum; intro i _
  apply sum_le_sum; intro j _
  split
  · exact Nat.zero_le _
  · exact (planDuels_total ..).le

#print axioms planDuels_mass
#print axioms planDuels_work

end Boost.Offset
