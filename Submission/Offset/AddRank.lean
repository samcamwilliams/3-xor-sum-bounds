/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Pi

noncomputable section
open scoped Classical
namespace Boost.Offset

theorem Cheap.pow {X Y Z : Type} {T : X → Y → Z → ℤ} {r : ℕ} (h : Cheap T r) (s : ℕ) :
    Cheap (fun (x : Fin s → X) (y : Fin s → Y) (z : Fin s → Z) =>
      ∏ t, T (x t) (y t) (z t)) (r ^ s) := by
  obtain ⟨D, hD, a, b, c, eqn⟩ := h
  let enum : Fin (r ^ s) ≃ (Fin s → Fin r) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨D ^ s, pow_pos hD _, fun i x => ∏ t, a (enum i t) (x t),
    fun i y => ∏ t, b (enum i t) (y t), fun z i => ∏ t, c (z t) (enum i t), ?_⟩
  intro x y z
  calc
    _ = ∑ v : Fin s → Fin r, (∏ t, c (z t) (v t)) *
        ((∏ t, a (v t) (x t)) * ∏ t, b (v t) (y t)) := Equiv.sum_comp enum _
    _ = ∏ t, ∑ i, c (z t) i * (a i (x t) * b i (y t)) := by
      rw [Fintype.prod_sum]
      simp only [Finset.prod_mul_distrib]
    _ = _ := by simp only [eqn, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow]

theorem cheap_of_add_index {X Y Z : Type} {n : ℕ} (u : X → ℕ) (v : Y → ℕ) (w : Z → ℕ → ℤ)
    (h : ∀ x y, u x + v y < n) : Cheap (fun x y z => w z (u x + v y)) n := by
  let M := Matrix.vandermonde (fun i : Fin n => (i.val : ℤ))
  have hM : 0 < M.det := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => sub_pos.mpr ?_
    exact Int.ofNat_lt.mpr (show i < j from Finset.mem_Ioi.mp hj)
  let W : Matrix Z (Fin n) ℤ := Matrix.of fun z j => w z j.val
  refine ⟨M.det.toNat, by omega, fun i x => (i.val : ℤ) ^ u x,
    fun i y => (i.val : ℤ) ^ v y, fun z i => (W * M.adjugate) z i, ?_⟩
  intro x y z
  let j : Fin n := ⟨u x + v y, h x y⟩
  simp_rw [← pow_add]
  change ((W * M.adjugate) * M) z j = (M.det.toNat : ℤ) * W z j
  rw [Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_apply, smul_eq_mul, Int.toNat_of_nonneg hM.le]

theorem addRank_one (p : ℕ) [NeZero p] :
    Cheap (fun x y z : ZMod p => if x + y = z then 1 else 0) (2 * p) := by
  have h : ∀ x y : ZMod p, x.val + y.val < 2 * p := fun x y => by
    rw [two_mul]
    exact Nat.add_lt_add (ZMod.val_lt x) (ZMod.val_lt y)
  simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using
    cheap_of_add_index ZMod.val ZMod.val
      (fun (z : ZMod p) (j : ℕ) => if (j : ZMod p) = z then 1 else 0) h

theorem addRank (p c : ℕ) [Fact p.Prime] :
    Cheap (fun x y z : Fin c → ZMod p => if x + y = z then 1 else 0) ((2 * p)^c) := by
  have he (x y z : Fin c → ZMod p) : (∏ t, if x t + y t = z t then (1 : ℤ) else 0) =
      if x + y = z then 1 else 0 := by
    rw [Fintype.prod_ite_zero, Finset.prod_const_one]
    by_cases h : ∀ i, x i + y i = z i <;> simp [funext_iff, h]
  simpa only [he] using (addRank_one p).pow c

end Boost.Offset
