/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Assemble
import Submission.Pocket.Mask
import Submission.Tilt.Anti

noncomputable section
open scoped Classical
open Fintype (card)
open Finset
namespace Boost.Shell
open Mid (Bits)
open Mid.FrameBuild (bits_card)
open Turn Turn.Tilt Pocket.Placement

set_option maxHeartbeats 1200000
variable {n : ℕ} (hc : Valid) (s t : Form n) (a : Shifts n)

def arm := univ.image (trim hc s t a)

theorem arm_small : ((arm hc s t a).card : ℚ) ≤
    2^(630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) * ∏ i, (1/2:ℚ)^size s t i (a i) := by
  let V := {x // mask s x}
  let H (x : V) := mask t (shift (-a) x.val)
  let T := {x : V // ¬ H x}
  have he : card {x : V // H x} = ∑ i, size s t i (a i) := by
    rw [← free_card]
    apply Fintype.card_congr
    refine ⟨fun x => ⟨shift (-a) x.val.val, x.property, ?_⟩,
      fun x => ⟨⟨shift a x.val,x.property.2⟩,?_⟩,?_,?_⟩
    · simpa [shift] using x.val.property
    · simpa [H,shift] using x.property.1
    · intro x; apply Subtype.ext; apply Subtype.ext; simp [shift]
    · intro x; apply Subtype.ext; simp [shift]
  have ht : card T + (∑ i, size s t i (a i)) = 630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n := by
    rw [← he, show 630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n = card V from (card_mask hc s).symm]
    unfold T
    rw [Fintype.card_subtype_compl,Nat.sub_add_cancel (Fintype.card_subtype_le _)]
  let read (w : ↥(arm hc s t a)) (x : T) := addrY hc s w.val x.val
  have inj : Function.Injective read := by
    rintro ⟨w,hw⟩ ⟨z,hz⟩ eq
    apply Subtype.ext
    apply (addrY hc s).injective
    funext x
    by_cases h : H x
    · obtain ⟨y,_,rfl⟩ := mem_image.mp hw
      obtain ⟨v,_,rfl⟩ := mem_image.mp hz
      simp only [trim,blend,Equiv.apply_symm_apply,if_pos (show mask t (shift (-a) x.val) from h)]
    exact congrFun eq ⟨x,h⟩
  have h := Fintype.card_le_of_injective read inj
  rw [Fintype.card_coe,Fintype.card_fun,ZMod.card] at h
  apply (Nat.cast_le.mpr h).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,prod_pow_eq_pow_sum,one_div,inv_pow,← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← pow_add,ht]

variable {tdim : ℕ} (F : Septs tdim → Form n)

def toll (i : Septs tdim) (a : Shifts n) := ∑ j,
  (arm hc (F j) (F (i+j)) a).card

variable {drop : ℕ}
theorem toll_zero (hd : drop ≤ 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*n) (ht : 7^tdim ≤ 2^(43980750137441719304197615694173917115275403164846166623083395963833562479678350936628681387366816*n)) : toll hc F 0 0 ≤ 2^(630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n-drop) := by
  have h (j : Septs tdim) : (arm hc (F j) (F (0+j)) 0).card ≤ 1 := by
    rw [zero_add]
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hz
    unfold trim blend
    congr 1
    funext x
    simp [shift,x.property]
  apply (sum_le_sum fun j _ => h j).trans
  rw [sum_const,card_univ,septs_card,smul_eq_mul,mul_one]
  exact ht.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem toll_avg (hd : drop ≤ 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*n) (ht : 7^tdim ≤ 2^(43980750137441719304197615694173917115275403164846166623083395963833562479678350936628681387366816*n)) (i : Septs tdim) :
    (∑ a, (toll hc F i a : ℚ)) / (card (Shifts n) : ℚ) ≤ 2^(630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n-drop) := by
  simp only [toll,Nat.cast_sum]
  rw [sum_comm,sum_div]
  calc
    _ ≤ ∑ _j : Septs tdim, (2:ℚ)^(630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) * (1/2)^(44980750137441719304197615694173917115275403164846166623083395963833562479678350936628681387366816*n) := by
      apply sum_le_sum
      intro j _
      refine (div_le_div_of_nonneg_right (sum_le_sum fun a _ => arm_small hc (F j)
        (F (i+j)) a) (Nat.cast_nonneg _)).trans ?_
      rw [← mul_sum,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (anti _ _) (by positivity)
    _ ≤ _ := by
      rw [sum_const,card_univ,septs_card,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ) |>.mpr ht) (by positivity)).trans ?_
      rw [Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← pow_add,one_div,inv_pow,← div_eq_mul_inv]
      apply (div_le_iff₀ (by positivity)).mpr
      rw [← pow_add]
      exact pow_le_pow_right₀ (by decide) (by omega)

end Boost.Shell
