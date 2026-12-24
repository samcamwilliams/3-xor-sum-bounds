/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.CodeDefs
import Submission.Offset.ShiftMath

noncomputable section
open scoped Classical
open Finset
namespace Boost.Joint
open Boost.Offset

variable {L : ℕ} (u : ℕ) (S : Finset (Mask L)) (hne : S.Nonempty)

namespace Code

variable {m s : ℕ}

def cost (M : Fin m → Wrd (Mask L) s) (x : Wrd ↥S s) : ℕ :=
  ∑ i, ∏ t, miss u (M i t) (x t).val

def nextWord (M : Fin m → Wrd (Mask L) s) : Wrd (Mask L) s :=
  letI := hne.to_subtype
  Subtype.val ∘ pick false (cost u S M)

def append (M : Fin m → Wrd (Mask L) s) (v : Wrd (Mask L) s) : Fin (m + 1) → Wrd (Mask L) s :=
  Fin.snoc M v

theorem nextWord_mem (M : Fin m → Wrd (Mask L) s) (t : Fin s) : nextWord u S hne M t ∈ S := by
  let _ := hne.to_subtype
  exact (pick false (cost u S M) t).property

theorem cost_total (M : Fin m → Wrd (Mask L) s) (b : ℕ)
    (hrow : ∀ i t, ∑ j ∈ S, miss u (M i t) j ≤ S.card * b) :
    (∑ x, cost u S M x) ≤ m * (S.card * b) ^ s := by
  unfold cost
  rw [sum_comm]
  have h (i : Fin m) : (∑ x : Wrd ↥S s, ∏ t, miss u (M i t) (x t).val) ≤ (S.card * b) ^ s := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin s => ↥S) (fun t j => miss u (M i t) j.val)]
    apply le_trans (prod_le_pow_card _ _ (S.card * b) ?_)
    · rw [card_univ, Fintype.card_fin]
    · intro t _
      rw [sum_coe_sort S (miss u (M i t))]
      exact hrow i t
  simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using
    sum_le_card_nsmul univ _ _ (fun i _ => h i)

theorem nextWord_bound (M : Fin m → Wrd (Mask L) s) (b : ℕ)
    (hrow : ∀ i t, ∑ j ∈ S, miss u (M i t) j ≤ S.card * b) :
    (∑ i, ∏ t, miss u (M i t) (nextWord u S hne M t)) ≤ m * b ^ s := by
  let _ := hne.to_subtype
  have h := (pick_min (cost u S M)).trans (cost_total u S M b hrow)
  rw [Fintype.card_coe, mul_pow, mul_left_comm m] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (card_pos.mpr hne))

theorem miss_symm {i j : Mask L} (h : i.card = j.card) : miss u i j = miss u j i := by
  have hi := card_sdiff_add_card_inter i j
  have hj := card_sdiff_add_card_inter j i
  rw [inter_comm] at hj
  rw [miss, miss, show (i \ j).card = (j \ i).card by omega]

theorem load_append (M : Fin m → Wrd (Mask L) s) (v : Wrd (Mask L) s)
    (hsize : ∀ i t, (M i t).card = (v t).card) :
    load u (append M v) = load u M + 2 * ∑ i, ∏ t, miss u (M i t) (v t) := by
  have hs (i : Fin m) (t : Fin s) : miss u (v t) (M i t) = miss u (M i t) (v t) :=
    miss_symm u (hsize i t).symm
  have hn (i : Fin m) : Fin.last m ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
  unfold load
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc (n := m), append, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.castSucc_ne_last, hn, if_false, if_true, (Fin.castSucc_injective m).eq_iff,
    hs, sum_add_distrib, add_zero]
  ring

end Code

open Code

def design : (m s : ℕ) → Fin m → Wrd (Mask L) s
  | 0, _ => Fin.elim0
  | m + 1, s => append (design m s) (nextWord u S hne (design m s))

theorem design_mem (m s : ℕ) (i : Fin m) (t : Fin s) : design u S hne m s i t ∈ S := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.lastCases with
    | last => rw [design, append, Fin.snoc_last]; exact nextWord_mem u S hne _ _
    | cast i => rw [design, append, Fin.snoc_castSucc]; exact ih i

theorem design_load (m s b : ℕ) (hsize : ∀ i ∈ S, ∀ j ∈ S, i.card = j.card)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, miss u i j ≤ S.card * b) :
    load u (design u S hne m s) ≤ m ^ 2 * b ^ s := by
  induction m with
  | zero => simp [load]
  | succ m ih =>
    have hmem := design_mem u S hne m s
    rw [design, load_append u _ _ (fun i t => hsize _ (hmem i t) _ (nextWord_mem u S hne _ t))]
    apply le_trans (Nat.add_le_add ih (Nat.mul_le_mul_left 2
      (nextWord_bound u S hne _ b (fun i t => hrow _ (hmem i t)))))
    calc
      _ = (m ^ 2 + 2 * m) * b ^ s := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)

end Boost.Joint
