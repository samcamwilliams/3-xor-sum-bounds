/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.DenseRank

noncomputable section
open scoped Classical
namespace Boost.Joint.FFT
open Offset Dense
open Fintype (card)

variable {K H E C : Type} [AddCommGroup K] [AddCommGroup H] [AddCommGroup E]
  [AddCommGroup C] {L s : ℕ} (w : Fin L → K × H)

abbrev Output (K : Type) (L : ℕ) (E C : Type) := ((K × Cube L) × E) × C

def slot (x : K × H) (y : Cube L) (z : K × Cube L) : ℤ :=
  (if x = chart w z then 1 else 0) * (if y = z.2 then 1 else 0)

theorem slot_rank [Fintype K] : Cheap (slot w) (card (K × Cube L)) := by
  let enum := Fintype.equivFin (K × Cube L)
  refine ⟨1, by decide, fun i x => if x = chart w (enum.symm i) then 1 else 0,
    fun i y => if y = (enum.symm i).2 then 1 else 0,
    fun z i => if i = enum z then 1 else 0, ?_⟩
  intro x y z
  rw [Finset.sum_eq_single (enum z)]
  · simp [slot]
  · intro i _ hi
    simp only [hi, if_false, zero_mul]
  · simp

theorem pos_rank [DecidableEq E] {q : ℕ}
    (hp : Cheap (fun x y z : E => if x + y = z then 1 else 0) q) :
    Cheap (fun x y z : E => if x = z + y then 1 else 0) q := by
  obtain ⟨D, hD, a, b, c, h⟩ := hp
  refine ⟨D, hD, a, fun i y => b i (-y), c, ?_⟩
  intro x y z
  simpa only [← sub_eq_add_neg, sub_eq_iff_eq_add] using h x (-y) z

def kernel (x : X K H E C) (y : Y L E C) (z : Output K L E C) : ℤ :=
  slot w x.1.1 y.1.1 z.1.1 * (if x.1.2 = z.1.2 + y.1.2 then 1 else 0) *
    (if x.2 + y.2 = z.2 then 1 else 0)

theorem rank [Fintype K] [DecidableEq E] [DecidableEq C] {q R : ℕ}
    (hp : Cheap (fun x y z : E => if x + y = z then 1 else 0) q)
    (hc : Cheap (fun x y z : C => if x + y = z then 1 else 0) R) :
    Cheap (kernel (E := E) (C := C) w) (card (K × Cube L) * q * R) := by
  have heq : kernel (E := E) (C := C) w = fun x y z =>
      slot w x.1.1 y.1.1 z.1.1 * (if x.1.2 = z.1.2 + y.1.2 then 1 else 0) *
        (if x.2 + y.2 = z.2 then 1 else 0) := by
    funext x y z
    unfold kernel
    split_ifs <;> rfl
  rw [heq]
  exact ((slot_rank w).prod (pos_rank hp)).prod hc

def source (y : Wrd (Y L E C) s) (z : Wrd (Output K L E C) s) : Wrd (X K H E C) s :=
  fun t => ((chart w (z t).1.1, (z t).1.2 + (y t).1.2), (z t).2 - (y t).2)

theorem kernel_iff (x : X K H E C) (y : Y L E C) (z : Output K L E C) :
    kernel w x y z = if x = ((chart w z.1.1, z.1.2 + y.1.2), z.2 - y.2) ∧
      y.1.1 = z.1.1.2 then 1 else 0 := by
  simp only [kernel, slot, Prod.ext_iff, eq_sub_iff_add_eq]
  split_ifs <;> simp_all

theorem prod_kernel (x : Wrd (X K H E C) s) (y : Wrd (Y L E C) s)
    (z : Wrd (Output K L E C) s) :
    (∏ t, kernel w (x t) (y t) (z t)) =
      if x = source w y z ∧ (fun t => (y t).1.1) = (fun t => (z t).1.1.2) then 1 else 0 := by
  simp_rw [kernel_iff]
  rw [Fintype.prod_ite_zero, Finset.prod_const_one]
  simp only [funext_iff, forall_and, source]

end Boost.Joint.FFT
