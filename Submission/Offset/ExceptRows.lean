/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.ExceptSide

noncomputable section
open scoped Classical
namespace Boost.Offset.Except
open Finset Join

structure Row (C A : Type) (m s : ℕ) where
  i : Fin m
  j : Fin m
  key : ℕ
  color : Wrd C s
  data : Wrd A s
  wt : ℤ

variable {m s : ℕ} {C A B Z M : Type}

def row (T : Sides C A m s) (i j : Fin m) (u : Fin (T i j).len) : Row C A m s :=
  ⟨i,j,(T i j).key u,(T i j).color u,(T i j).data u,(T i j).wt u⟩

def ij (t : Fin (m*m)) : Fin m × Fin m := finProdFinEquiv.symm t

def cut (i j : Fin m) (n : ℕ) := if i = j then 0 else n

def liftIdx (i j : Fin m) {n : ℕ} (k : Fin (cut i j n)) : Fin n :=
  ⟨k.val, k.isLt.trans_le (by unfold cut; split <;> omega)⟩

def sizes (T : Sides C A m s) (t : Fin (m*m)) :=
  cut (ij t).1 (ij t).2 (T (ij t).1 (ij t).2).len

def full (T : Sides C A m s) := ∑ t, sizes T t

def flat (T : Sides C A m s) (k : Fin (full T)) : Row C A m s :=
  let r := (roster (sizes T)).symm k
  row T (ij r.1).1 (ij r.1).2 (liftIdx _ _ r.2)

theorem grid_sum [AddCommMonoid M] (f : Fin m → Fin m → M) :
    (∑ t : Fin (m*m), f (ij t).1 (ij t).2) = ∑ i, ∑ j, f i j := by
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp finProdFinEquiv.symm (fun t : Fin m × Fin m => f t.1 t.2)

theorem full_eq (T : Sides C A m s) : full T = offSum fun i j => (T i j).len :=
  grid_sum (fun i j => cut i j (T i j).len)

theorem cost_eq (L : Sides C A m s) (R : Sides C B m s) :
    full L + full R = duelWork (duels L R) := by
  simp only [full_eq, duelWork, offSum, duels, Side.duel, Duel.work, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem sum_cut [AddCommMonoid M] (i j : Fin m) (n : ℕ) (f : Fin n → M) :
    (∑ v : Fin (cut i j n), f (liftIdx i j v)) = if i = j then 0 else ∑ v, f v := by
  by_cases h : i = j
  · rw [if_pos h]
    apply sum_eq_zero
    intro v _
    have := v.isLt
    simp [cut,h] at this
  · rw [if_neg h]
    exact Fintype.sum_equiv (finCongr (show cut i j n = n from if_neg h)) _ _ (fun _ => rfl)

theorem sum_flat [AddCommMonoid M] (T : Sides C A m s) (f : Row C A m s → M) :
    (∑ k, f (flat T k)) = ∑ i, ∑ j, if i = j then 0 else ∑ u, f (row T i j u) := by
  let g (r : FlatIdx (sizes T)) := f (row T (ij r.1).1 (ij r.1).2 (liftIdx _ _ r.2))
  refine (Equiv.sum_comp (roster (sizes T)).symm g).trans ?_
  rw [Fintype.sum_sigma]
  refine Eq.trans ?_ (grid_sum (fun i j => if i = j then 0 else ∑ u, f (row T i j u)))
  exact sum_congr rfl fun t _ => sum_cut (ij t).1 (ij t).2 _ (fun u => f (row T _ _ u))

variable [Fintype C] [AddCommGroup C]

def tag (side : Bool) (δ : Fin m → Wrd C s) (r : Row C A m s) :=
  code (code r.i.val r.j.val) (code r.key (Radix.code (r.color - δ (if side then r.i else r.j))))

theorem tag_eq (δ : Fin m → Wrd C s) (a : Row C A m s) (b : Row C B m s) :
    tag true δ a = tag false δ b ↔ a.i = b.i ∧ a.j = b.j ∧ a.key = b.key ∧
      a.color - b.color = δ a.i - δ b.j := by
  simp only [tag, code_eq, ← Fin.ext_iff, Bool.false_eq_true, if_false, if_true,
    Radix.code_injective.eq_iff, and_assoc]
  have he : a.color - δ a.i = b.color - δ b.j ↔ a.color - b.color = δ a.i - δ b.j := by
    rw [sub_eq_sub_iff_add_eq_add, sub_eq_sub_iff_add_eq_add]
    simp [add_comm]
  rw [he]

theorem sum_match [AddCommMonoid M] (L : Sides C A m s) (R : Sides C B m s)
    (δ : Fin m → Wrd C s) (f : Row C A m s → Row C B m s → M) :
    (∑ a, ∑ b, if tag true δ (flat L a) = tag false δ (flat R b) then
      f (flat L a) (flat R b) else 0) = ∑ i, ∑ j, if i = j then 0 else
        ∑ u, ∑ v, if (L i j).key u = (R i j).key v ∧
          (L i j).color u - (R i j).color v = δ i - δ j then
          f (row L i j u) (row R i j v) else 0 := by
  rw [sum_flat L (fun a => ∑ b, if tag true δ a = tag false δ (flat R b) then f a (flat R b) else 0)]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  split_ifs with h
  · rfl
  apply sum_congr rfl; intro u _
  rw [sum_flat R (fun b => if tag true δ (row L i j u) = tag false δ b then f (row L i j u) b else 0)]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [sum_eq_single_of_mem j (mem_univ _), if_neg h]
    · simp only [tag_eq, row, true_and]
    · intro j' _ hj; simp [tag_eq, row, Ne.symm hj]
  · intro i' _ hi; simp [tag_eq, row, Ne.symm hi]

theorem hit_eq (L : Sides C A m s) (R : Sides C B m s) (δ : Fin m → Wrd C s) :
    (∑ a, ∑ b, if tag true δ (flat L a) = tag false δ (flat R b) then 1 else 0) =
      duelHits (duels L R) δ := sum_match L R δ (fun _ _ => 1)

variable [Fintype Z]

def resultKey (mix : A → B → Z) (a : Row C A m s) (b : Row C B m s) :=
  code a.i.val (Radix.code (mixed mix a.data b.data))

def store (mix : A → B → Z) (L : Sides C A m s) (R : Sides C B m s)
    (δ : Fin m → Wrd C s) (k : ℕ) : ℤ :=
  ∑ a, ∑ b, if tag true δ (flat L a) = tag false δ (flat R b) ∧
    resultKey mix (flat L a) (flat R b) = k then (flat L a).wt * (flat R b).wt else 0

theorem store_eq (mix : A → B → Z) (L : Sides C A m s) (R : Sides C B m s)
    (δ : Fin m → Wrd C s) (i : Fin m) (z : Wrd Z s) :
    store mix L R δ (code i.val (Radix.code z)) = sideAnswers mix L R δ i z := by
  unfold store
  simp only [ite_and]
  rw [sum_match L R δ (fun a b => if resultKey mix a b = code i.val (Radix.code z)
    then a.wt * b.wt else 0)]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp only [resultKey, code_eq, Radix.code_injective.eq_iff, row,
      true_and, sideAnswers, Side.answer, ite_and]
  · intro j _ hj
    simp [resultKey, code_eq, ← Fin.ext_iff, row, hj]

end Boost.Offset.Except
