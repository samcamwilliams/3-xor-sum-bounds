/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Mid.Defs
import Submission.Joint.FFTRank
import Submission.Offset.Scatter

noncomputable section
open scoped Classical
namespace Boost.Mid.Full
open Joint Offset
open Fintype (card)

variable {G E C : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup C]
    {m s : ℕ} (D : Jobs G E C s) (F : Slot G m s) (δ : Fin m → Wrd C s)

def kernel (x y z : E × C) : ℤ :=
  (if x.1 = z.1 + y.1 then 1 else 0) * (if x.2 + y.2 = z.2 then 1 else 0)

theorem rank [DecidableEq E] [DecidableEq C] {q R : ℕ}
    (hp : Cheap (fun x y z : E => if x + y = z then 1 else 0) q)
    (hc : Cheap (fun x y z : C => if x + y = z then 1 else 0) R) :
    Cheap (kernel (E := E) (C := C)) (q * R) := by
  have heq : kernel (E := E) (C := C) = fun x y z =>
      (if x.1 = z.1 + y.1 then 1 else 0) * (if x.2 + y.2 = z.2 then 1 else 0) := by
    funext x y z
    unfold kernel
    split_ifs <;> rfl
  rw [heq]
  exact (FFT.pos_rank hp).prod hc

def source (y z : Wrd (E × C) s) : Wrd (E × C) s :=
  fun t => ((z t).1 + (y t).1, (z t).2 - (y t).2)

theorem kernel_iff (x y z : E × C) :
    kernel x y z = if x = (z.1 + y.1, z.2 - y.2) then 1 else 0 := by
  simp only [kernel, Prod.ext_iff, eq_sub_iff_add_eq]
  split_ifs <;> simp_all

theorem prod_kernel (x y z : Wrd (E × C) s) :
    (∏ t, kernel (x t) (y t) (z t)) = if x = source y z then 1 else 0 := by
  simp_rw [kernel_iff]
  rw [Fintype.prod_ite_zero, Finset.prod_const_one]
  simp only [funext_iff, source]
  split_ifs <;> rfl

def first (x : Wrd (E × C) s) : ℤ :=
  if (D 0).f F.x (Prod.fst ∘ x) = Prod.snd ∘ x then (D 0).wf F.x (Prod.fst ∘ x) else 0

def key (j : Fin m) (v : Wrd E s) : Wrd (E × C) s :=
  Dense.pack v ((D 0).g (F.y j) v + δ j)

def weight (j : Fin m) (v : Wrd E s) : ℤ := (D 0).wg (F.y j) v

def target (i : Fin m) (t : Wrd E s) : Wrd (E × C) s :=
  Dense.pack t ((D t).tag (F.x + F.y i) + δ i)

private theorem target_entry (i j : Fin m) (u t : Wrd E s) :
    first D F (source (key D F δ j (u - t)) (target D F δ i t)) * weight D F j (u - t) =
      entry D F δ i j u t := by
  change (if (D 0).f F.x (t + (u - t)) = ((D t).tag (F.x + F.y i) + δ i) -
      ((D 0).g (F.y j) (u - t) + δ j) then (D 0).wf F.x (t + (u - t)) else 0) *
    (D 0).wg (F.y j) (u - t) = _
  rw [add_comm t, sub_add_cancel]
  simp only [entry, tint, sub_eq_sub_iff_add_eq_add]
  simp only [eq_sub_iff_add_eq, add_assoc, add_comm (δ i) ((D t).tag _), ite_mul, zero_mul]

variable [Fintype E] [Fintype C]

omit [AddCommGroup G] in
private theorem sum_first (y z : Wrd (E × C) s) :
    (∑ x, (∏ t, kernel (x t) (y t) (z t)) * first D F x) = first D F (source y z) := by
  simp [prod_kernel, ite_mul]

omit [AddCommGroup E] [AddCommGroup C] in
private theorem scatter_sum (k : Fin m → Wrd E s → Wrd (E × C) s)
    (wt : Fin m → Wrd E s → ℤ) (f : Wrd (E × C) s → ℤ) :
    (∑ y, f y * scat k wt y) = ∑ j, ∑ v, f (k j v) * wt j v := by
  unfold scat
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp [mul_ite]

def table (z : Wrd (E × C) s) : ℤ :=
  ∑ x, ∑ y, (∏ t, kernel (x t) (y t) (z t)) *
    (first D F x * scat (key D F δ) (weight D F) y)

theorem table_target (i : Fin m) (t : Wrd E s) :
    table D F δ (target D F δ i t) = total D F δ i t := by
  unfold table total
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, sum_first]
  rw [scatter_sum (key D F δ) (weight D F)]
  refine Finset.sum_congr rfl fun j _ => ?_
  symm
  let shift : Wrd E s ≃ Wrd E s :=
    ⟨fun u => u - t, fun v => v + t, fun _ => sub_add_cancel _ _, fun _ => add_sub_cancel_right _ _⟩
  exact Fintype.sum_equiv shift _ _ fun u => (target_entry D F δ i j u t).symm

omit [Fintype C] in
theorem total_bound (B : ℕ) (hb : ∀ x y, ((D 0).wf x y).natAbs ≤ B ∧ ((D 0).wg x y).natAbs ≤ B)
    (i : Fin m) (t : Wrd E s) :
    (total D F δ i t).natAbs ≤ m * (card E ^ s * (B * B)) := by
  unfold total
  refine (Int.natAbs_sum_le _ _).trans ?_
  have bound (j : Fin m) : (∑ u, entry D F δ i j u t).natAbs ≤ card E ^ s * (B * B) := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _u : Wrd E s, B * B := by
        apply Finset.sum_le_sum
        intro u _
        unfold entry
        split
        · rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (hb _ _).1 (hb _ _).2
        · simp
      _ = _ := by simp [Wrd]
  exact (Finset.sum_le_sum (fun j _ => bound j)).trans (by simp)

end Boost.Mid.Full
