/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.DenseRank
import Submission.Offset.Scatter

noncomputable section
open scoped Classical
namespace Boost.Offset.Dense

variable {K H E C : Type} [AddCommGroup K] [AddCommGroup H] [AddCommGroup C]
  {L m s : ℕ} (w : Fin L → K × H) (P : Plan (K × H) L m s) (D : Job (K × H) E C s)
  (a b : Wrd (K × H) s) (δ : Fin m → Wrd C s)

def first (x : Wrd (X K H E C) s) : ℤ :=
  let g := a - fun t => (x t).1.1
  let u := fun t => (x t).1.2
  if D.f g u = (fun t => (x t).2) then D.wf g u else 0

def addr (j : Fin m) (p : Wrd (Cube L × E) s) : Wrd (K × H) s :=
  b + P.offsets j + fun t => bits w (clip (P.masks j t) (p t).1)

def key (j : Fin m) (p : Wrd (Cube L × E) s) : Wrd (Y L E C) s :=
  pack p (D.g (addr w P b j p) (Prod.snd ∘ p) + δ j)

def weight (j : Fin m) (p : Wrd (Cube L × E) s) : ℤ :=
  D.wg (addr w P b j p) (Prod.snd ∘ p)

def query (i : Fin m) (z : Wrd (K × Cube L) s) : Wrd (Z K L C) s :=
  pack z (D.tag (leftAt w a z + rightAt w P b i z) + δ i)

variable [Fintype K] [Fintype H] [Fintype C] [Fintype E]

private theorem sum_first (y : Wrd (Y L E C) s) (z : Wrd (Z K L C) s) :
    (∑ x, (∏ t, tensor w (x t) (y t) (z t)) * first D a x) =
      if (fun t => (y t).1.1) = (fun t => (z t).1.2) then first D a (argX w y z) else 0 := by
  rw [Finset.sum_eq_single (argX w y z)]
  · rw [prod_tensor]
    simp only [true_and, ite_mul, one_mul, zero_mul]
  · intro x _ hx
    simp only [prod_tensor, hx, false_and, if_false, zero_mul]
  · simp

private theorem scatter_sum {A B : Type} [Fintype A] [Fintype B]
    (k : Fin m → Wrd A s → Wrd B s) (wt : Fin m → Wrd A s → ℤ) (F : Wrd B s → ℤ) :
    (∑ y, F y * scat k wt y) =
      ∑ j, ∑ p, F (k j p) * wt j p := by
  unfold scat
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp [mul_ite]

def aggregate (z : Wrd (Z K L C) s) : ℤ :=
  ∑ x, ∑ y, (∏ t, tensor w (x t) (y t) (z t)) *
    (first D a x * scat (key w P D b δ) (weight w P D b) y)

omit [Fintype K] [Fintype H] [Fintype C] [Fintype E] in
private theorem query_entry (i j : Fin m) (z : Wrd (K × Cube L) s) (u : Wrd E s) :
    first D a (argX w (key w P D b δ j (pack (Prod.snd ∘ z) u)) (query w P D a b δ i z)) *
      weight w P D b j (pack (Prod.snd ∘ z) u) = entry w P D a b δ i j z u := by
  change (if D.f (leftAt w a z) u = (D.tag (leftAt w a z + rightAt w P b i z) + δ i) -
      (D.g (rightAt w P b j z) u + δ j) then D.wf (leftAt w a z) u else 0) *
    D.wg (rightAt w P b j z) u = _
  simp only [entry, hit, eq_sub_iff_add_eq, add_assoc, ite_mul, zero_mul]

theorem aggregate_query (i : Fin m) (z : Wrd (K × Cube L) s) :
    aggregate w P D a b δ (query w P D a b δ i z) = dense w P D a b δ i z := by
  unfold aggregate dense
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, sum_first]
  rw [scatter_sum (key w P D b δ) (weight w P D b)]
  refine Finset.sum_congr rfl fun j _ => ?_
  symm
  let emb := fun u : Wrd E s => pack (Prod.snd ∘ z) u
  have hi : Function.Injective emb := by
    intro u v he
    exact funext fun t => congrArg Prod.snd (congrFun he t)
  refine Fintype.sum_of_injective emb hi _ _ ?_ ?_
  · intro p hp
    have hn : ¬(fun t => (p t).1) = (fun t => (z t).2) := by
      intro he
      apply hp
      refine ⟨Prod.snd ∘ p, funext fun t => Prod.ext ?_ rfl⟩
      exact (congrFun he t).symm
    split
    · next he => exact (hn he).elim
    · exact zero_mul _
  · intro u
    split
    · exact (query_entry w P D a b δ i j z u).symm
    · next hn => exact (hn rfl).elim

omit [Fintype K] [Fintype H] [Fintype C] in
theorem dense_bound (B : ℕ) (hb : ∀ x y, (D.wf x y).natAbs ≤ B ∧ (D.wg x y).natAbs ≤ B)
    (i : Fin m) (z : Wrd (K × Cube L) s) :
    (dense w P D a b δ i z).natAbs ≤ m * (Fintype.card E ^ s * (B * B)) := by
  unfold dense
  refine (Int.natAbs_sum_le _ _).trans ?_
  have bound (j : Fin m) : (∑ u, entry w P D a b δ i j z u).natAbs ≤
      Fintype.card E ^ s * (B * B) := by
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

end Boost.Offset.Dense
