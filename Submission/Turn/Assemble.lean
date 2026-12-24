/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Wheel.Assemble
import Submission.Turn.Defs

noncomputable section
open scoped Classical
open Fintype (card)
open Finset
namespace Boost.Wheel.Sites.Site
open Mid (Bits)
open Mid.FrameBuild (bits_card)
open Turn (Body Rotor)

variable {f b h t a : ℕ} (S : Site)

variable (E : Septs h ≃+ Septs t × Septs a) (R : Septs t → S.F)
  (Z : Turn.RBits f (Nat.pair t b) ≃ Septs t × S.Z) (Y : Bits f ≃ S.Y) (L : Septs h →+ S.H)

def buildRotor : Rotor f (Nat.pair t b) h where
  run d w :=
    let i := (Z w.1).1
    let j := (E d).1 + i
    let v := S.act (R i) (R j) (L d) ((Z w.1).2, Y w.2)
    (Z.symm (j, v.1), Y.symm v.2)
  zero w := by simp [S.zero]
  add d e w := by
    simp only [map_add, Prod.fst_add, add_assoc, Equiv.apply_symm_apply]
    rw [S.comp _ (R ((E e).1 + (Z w.1).1))]

theorem rotor_area (d : Septs h) :
    ((S.buildRotor E R Z Y L).area d : ℚ) ≤ S.expense E R d (L d) := by
  choose set size mem using fun i : Septs t => S.bound (R i) (R ((E d).1+i)) (L d)
  let cover (i : Septs t) := (set i).image (fun x => (Z.symm (i,x.1), Y.symm x.2))
  have hsub : (univ.image fun w : Body f (Nat.pair t b) => (w.1, ((S.buildRotor E R Z Y L).run d w).2)) ⊆
      univ.biUnion cover := by
    intro x hx
    obtain ⟨w, _, rfl⟩ := mem_image.mp hx
    refine mem_biUnion.mpr ⟨(Z w.1).1, mem_univ _, ?_⟩
    apply mem_image.mpr
    refine ⟨_, mem (Z w.1).1 ((Z w.1).2,Y w.2), ?_⟩
    simp [buildRotor]
  apply (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  exact sum_le_sum fun i _ => (Nat.cast_le.mpr (card_image_le (s := set i))).trans (size i)

theorem body_pair_card : card (Body f (Nat.pair t b)) = 7^t * 2^(f+b) := by
  rw [Fintype.card_prod, Turn.rbits_card, Nat.unpair_pair, bits_card, pow_add]
  ac_rfl

theorem rotor_assemble (hh : h = t+a) (hz : 2^b = card S.Z) (hy : 2^f = card S.Y) :
    ∃ P : Rotor f (Nat.pair t b) h, (∑ d, (P.area d : ℚ)) ≤
      (7:ℚ)^t * 2^(f+b) + 7^a * (7^t * (S.diag + 7^t * S.mix)) := by
  let E := split hh
  let Z : Turn.RBits f (Nat.pair t b) ≃ Septs t × S.Z := Fintype.equivOfCardEq (by
    rw [Turn.rbits_card, Nat.unpair_pair, Fintype.card_prod, septs_card, hz])
  let Y : Bits f ≃ S.Y := Fintype.equivOfCardEq (by rw [bits_card, hy])
  obtain ⟨R,hR⟩ := S.frames_bound (t := t)
  let C (d : Septs h) (x : S.H) := if d = 0 then (7:ℚ)^t * 2^(f+b) else S.expense E R d x
  obtain ⟨L,hL⟩ := random_linear S.seven C
  let P := S.buildRotor E R Z Y L
  refine ⟨P, le_trans ?_ (hL.trans ?_)⟩
  · refine sum_le_sum fun d _ => ?_
    unfold C
    split_ifs
    · have harea : P.area d ≤ card (Body f (Nat.pair t b)) := card_image_le.trans (by rw [card_univ])
      apply (Nat.cast_le.mpr harea).trans
      rw [body_pair_card]
      simp
    · exact S.rotor_area E R Z Y L d
  calc
    _ ≤ ∑ d : Septs h, ((if d = 0 then (7:ℚ)^t * 2^(f+b) else 0) +
        (∑ x, S.expense E R d x) / (card S.H : ℚ)) := by
      refine sum_le_sum fun d _ => ?_
      by_cases hd : d = 0
      · simp only [C, if_pos hd]
        exact le_add_of_nonneg_right (div_nonneg (sum_nonneg fun x _ =>
          sum_nonneg fun i _ => S.cost_nn _ _ _) (Nat.cast_nonneg _))
      · simp [C, hd]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_expense]
      simp only [sum_ite_eq', mem_univ, if_true]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hR (by positivity))

end Boost.Wheel.Sites.Site
