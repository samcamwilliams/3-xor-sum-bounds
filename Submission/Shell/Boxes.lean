/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Pi

noncomputable section
open scoped Classical
open Finset
namespace Boost.Shell

variable {s J t : ℕ} {A : Type*}

def degree (r : Fin s → Fin (J+1)) : ℕ := ∑ i, (J - (r i).val)

def cut (r : Fin s → Fin (J+1)) : ℕ := ∑ i, (J - (r i).val - 1)

def step (j a : Fin (J+1)) : ℤ :=
  (if j = a then 1 else 0) - (if j.val + 1 = a.val then 1 else 0)

def coef (t : ℕ) (r : Fin s → Fin (J+1)) : ℤ :=
  ∑ q : Fin s → Fin (J+1), if cut q < t ∨ degree q = 0 then
    ∏ i, step (q i) (r i) else 0

def boxFun (C : Fin (J+1) → Finset A) (t : ℕ) (x : Fin s → A) : ℤ :=
  ∑ r : Fin s → Fin (J+1), coef t r * ∏ i, if x i ∈ C (r i) then 1 else 0

theorem step_mem {j a : Fin (J+1)} : step j a = 1 ∨ step j a = -1 ∨ step j a = 0 := by
  unfold step
  split <;> split <;> decide

private theorem column_sum (a : Fin (J+1)) :
    ∑ j, step j a = if a = 0 then 1 else 0 := by
  unfold step
  rw [sum_sub_distrib]
  by_cases ha : a = 0
  · simp [ha]
  let b : Fin (J+1) := ⟨a.val - 1, by omega⟩
  have he (j : Fin (J+1)) : j.val + 1 = a.val ↔ j = b := by
    rw [Fin.ext_iff]
    have hp : a.val ≠ 0 := fun h => ha (Fin.ext h)
    dsimp [b]
    omega
  simp [he, ha]

private theorem step_bounds {q r : Fin s → Fin (J+1)}
    (h : ∏ i, step (q i) (r i) ≠ 0) : cut q ≤ degree r ∧ degree r ≤ degree q := by
  have hb (i : Fin s) : (q i).val ≤ (r i).val ∧ (r i).val ≤ (q i).val + 1 := by
    have hi := prod_ne_zero_iff.mp h i (mem_univ i)
    unfold step at hi
    split at hi
    · rename_i he
      rw [he]
      omega
    split at hi <;> omega
  constructor <;> apply sum_le_sum <;> intro i _ <;> have := hb i <;> omega

theorem coef_support {r : Fin s → Fin (J+1)} (ht : t ≤ s * J) (h : coef t r ≠ 0) :
    t ≤ degree r ∧ degree r ≤ t + s := by
  constructor
  · by_contra! hlt
    have he : coef t r = ∑ q : Fin s → Fin (J+1), ∏ i, step (q i) (r i) := by
      apply sum_congr rfl
      intro q _
      by_cases hp : ∏ i, step (q i) (r i) = 0
      · simp [hp]
      exact if_pos (Or.inl (lt_of_le_of_lt (step_bounds hp).1 hlt))
    rw [he, ← Fintype.prod_sum (κ := fun _ => Fin (J+1)) (fun i j => step j (r i))] at h
    have hr (i : Fin s) : r i = 0 := by
      have hi := prod_ne_zero_iff.mp h i (mem_univ i)
      simpa [column_sum] using hi
    have hd : degree r = s * J := by simp [degree, hr]
    omega
  · obtain ⟨q, _, hq⟩ := exists_ne_zero_of_sum_ne_zero h
    split at hq
    · rename_i hk
      have h₁ := (step_bounds hq).2
      have h₂ : degree q ≤ cut q + s := by
        calc
          _ ≤ ∑ i, ((J - (q i).val - 1) + 1) := sum_le_sum (fun i _ => by omega)
          _ = _ := by simp [sum_add_distrib, cut]
      omega
    contradiction

private def row (C : Fin (J+1) → Finset A) (x : A) (j : Fin (J+1)) : ℤ :=
  ∑ a, step j a * (if x ∈ C a then 1 else 0)

variable {zero : A} {C : Fin (J+1) → Finset A} {x : Fin s → A}

private theorem boxFun_full
    (hk : ∀ q : Fin s → Fin (J+1), (∏ i, row C (x i) (q i)) ≠ 0 →
      cut q < t ∨ degree q = 0) :
    boxFun C t x = ∏ i, if x i ∈ C 0 then 1 else 0 := by
  unfold boxFun coef
  simp only [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ q : Fin s → Fin (J+1), ∏ i, row C (x i) (q i) := by
      apply sum_congr rfl
      intro q _
      by_cases h : cut q < t ∨ degree q = 0
      · unfold row
        rw [Fintype.prod_sum (κ := fun _ => Fin (J+1))
          (fun i a => step (q i) a * (if x i ∈ C a then 1 else 0))]
        simp only [if_pos h, prod_mul_distrib]
      · have hz : (∏ i, row C (x i) (q i)) = 0 := by
          by_contra hn
          exact h (hk q hn)
        simp [h, hz]
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ => Fin (J+1)) (fun i j => row C (x i) j)]
      apply prod_congr rfl
      intro i _
      unfold row
      rw [sum_comm]
      simp only [← sum_mul, column_sum, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
        if_true]

variable [Fintype A]

private theorem row_witness (h0 : C 0 = {zero}) (hm : Monotone C)
    (hl : C (Fin.last J) = univ) {y : A} {j : Fin (J+1)} (h : row C y j ≠ 0) :
    ∃ a : Fin (J+1), J - j.val - 1 ≤ J - a.val ∧ y ∈ C a ∧
      (y = zero → j = Fin.last J ∧ a = Fin.last J) := by
  by_cases hj : j = Fin.last J
  · exact ⟨Fin.last J, by simp [hj], by simp [hl], fun _ => ⟨hj, rfl⟩⟩
  have hj' : j.val ≠ J := fun he => hj (Fin.ext he)
  let b : Fin (J+1) := ⟨j.val + 1, by omega⟩
  have he (a : Fin (J+1)) : j.val + 1 = a.val ↔ b = a := by rw [Fin.ext_iff]
  have hr : row C y j = (if y ∈ C j then 1 else 0) - (if y ∈ C b then 1 else 0) := by
    simp only [row, step, he, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, if_true]
  rw [hr] at h
  have hsub : C j ⊆ C b := hm (show j ≤ b from Nat.le_succ _)
  have hn : y ∉ C j := fun hy => h (by simp [hy, hsub hy])
  have hb : y ∈ C b := by
    by_contra hy
    exact h (by simp [hn, hy])
  refine ⟨b, by dsimp [b]; omega, hb, fun hy => ?_⟩
  exact (hn (hm (Fin.zero_le j) (by simp [hy, h0]))).elim

theorem boxFun_zero (h0 : C 0 = {zero}) (hm : Monotone C) (hl : C (Fin.last J) = univ)
    (t s : ℕ) : boxFun C t (fun _ : Fin s => zero) = 1 := by
  rw [boxFun_full]
  · simp [h0]
  intro q hq
  have he (i : Fin s) : q i = Fin.last J := by
    obtain ⟨_, _, _, ha⟩ := row_witness h0 hm hl (prod_ne_zero_iff.mp hq i (mem_univ i))
    exact (ha rfl).1
  exact Or.inr (by simp [degree, he])

theorem boxFun_support (h0 : C 0 = {zero}) (hm : Monotone C) (hl : C (Fin.last J) = univ)
    (hx : x ≠ fun _ => zero) (hf : boxFun C t x ≠ 0) :
    ∃ r : Fin s → Fin (J+1), t ≤ degree r ∧ ∀ i, x i ∈ C (r i) ∧
      (x i = zero → r i = Fin.last J) := by
  by_contra h
  apply hf
  rw [boxFun_full]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact prod_eq_zero (mem_univ i) (by simp [h0, hi])
  intro q hq
  left
  by_contra! hcut
  have hex (i : Fin s) := row_witness h0 hm hl (prod_ne_zero_iff.mp hq i (mem_univ i))
  choose r hr using hex
  exact h ⟨r, le_trans hcut (sum_le_sum (fun i _ => (hr i).1)),
    fun i => ⟨(hr i).2.1, fun hi => ((hr i).2.2 hi).2⟩⟩

end Boost.Shell
