/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.ChartRank
import Submission.Offset.Task

noncomputable section
open scoped Classical
namespace Boost.Offset

theorem Cheap.prod {X Y Z X' Y' Z' : Type} {T : X → Y → Z → ℤ} {U : X' → Y' → Z' → ℤ}
    {r r' : ℕ} (hT : Cheap T r) (hU : Cheap U r') :
    Cheap (fun (x : X × X') (y : Y × Y') (z : Z × Z') =>
      T x.1 y.1 z.1 * U x.2 y.2 z.2) (r * r') := by
  obtain ⟨D, hD, a, b, c, h⟩ := hT
  obtain ⟨D', hD', a', b', c', h'⟩ := hU
  let enum : Fin (r * r') ≃ Fin r × Fin r' := finProdFinEquiv.symm
  refine ⟨D * D', Nat.mul_pos hD hD',
    fun i x => a (enum i).1 x.1 * a' (enum i).2 x.2,
    fun i y => b (enum i).1 y.1 * b' (enum i).2 y.2,
    fun z i => c z.1 (enum i).1 * c' z.2 (enum i).2, ?_⟩
  intro x y z
  rw [Nat.cast_mul, mul_mul_mul_comm (D : ℤ), ← h, ← h', Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  rw [← Equiv.sum_comp enum]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

namespace Dense

variable {K H C E : Type} [AddCommGroup K] [AddCommGroup H] [AddCommGroup C] {L m s : ℕ}

abbrev X (K H E C : Type) := ((K × H) × E) × C
abbrev Y (L : ℕ) (E C : Type) := (Cube L × E) × C
abbrev Z (K : Type) (L : ℕ) (C : Type) := (K × Cube L) × C

def tensor (w : Fin L → K × H) (x : X K H E C) (y : Y L E C) (z : Z K L C) : ℤ :=
  chartTensor (bits w) x.1 y.1 z.1 * (if x.2 + y.2 = z.2 then 1 else 0)

theorem rank [Fintype K] [Fintype H] [Fintype E] [DecidableEq C] (w : Fin L → K × H) {q r R : ℕ}
    (hm : Submission.MMIntBilinear (Fintype.card K) q (Fintype.card E) r)
    (hv : Fintype.card (Cube L) ≤ Fintype.card H * q)
    (hc : Cheap (fun x y z : C => if x + y = z then 1 else 0) R) :
    Cheap (tensor (E := E) (C := C) w) (2 * Fintype.card H * r * R) := by
  have heq : tensor (E := E) (C := C) w = fun x y z =>
      chartTensor (bits w) x.1 y.1 z.1 * (if x.2 + y.2 = z.2 then 1 else 0) := by
    funext x y z
    by_cases h : x.2 + y.2 = z.2 <;> simp only [tensor, h, if_true, if_false]
  rw [heq]
  exact (chartRank (bits w) hm hv).prod hc

def pack {A B : Type} (x : Wrd A s) (y : Wrd B s) : Wrd (A × B) s := fun t => (x t, y t)

def argX (w : Fin L → K × H) (y : Wrd (Y L E C) s) (z : Wrd (Z K L C) s) :
    Wrd (X K H E C) s :=
  fun t => ((chart w (z t).1, (y t).1.2), (z t).2 - (y t).2)

theorem tensor_iff (w : Fin L → K × H) (x : X K H E C) (y : Y L E C) (z : Z K L C) :
    tensor w x y z = if x = ((chart w z.1, y.1.2), z.2 - y.2) ∧ y.1.1 = z.1.2 then 1 else 0 := by
  simp only [tensor, chartTensor, chart, Prod.ext_iff, eq_sub_iff_add_eq]
  split_ifs <;> simp_all

theorem prod_tensor (w : Fin L → K × H) (x : Wrd (X K H E C) s) (y : Wrd (Y L E C) s)
    (z : Wrd (Z K L C) s) :
    (∏ t, tensor w (x t) (y t) (z t)) =
      if x = argX w y z ∧ (fun t => (y t).1.1) = (fun t => (z t).1.2) then 1 else 0 := by
  simp_rw [tensor_iff]
  rw [Fintype.prod_ite_zero, Finset.prod_const_one]
  simp only [funext_iff, forall_and, argX]

end Dense
end Boost.Offset
