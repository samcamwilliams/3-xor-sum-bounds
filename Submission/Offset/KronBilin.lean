/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.Kron

noncomputable section
open scoped Classical
namespace Boost.Offset
open Tensor

variable {A B C R : Type} [Fintype A] [Fintype B] [Fintype R]
    (a : R → A → ℤ) (b : R → B → ℤ) (c : C → R → ℤ)

private theorem rotate_sums (h : R → A → B → ℤ) :
    (∑ r, ∑ x, ∑ y, h r x y) = ∑ x, ∑ y, ∑ r, h r x y := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem bilin_eq (D : ℤ) (T : A → B → C → ℤ)
    (h : ∀ x y z, (∑ r, c z r * (a r x * b r y)) = D * T x y z)
    {s : ℕ} (f : (Fin s → A) → ℤ) (g : (Fin s → B) → ℤ) (z : Fin s → C) :
    bilin a b c f g z = D ^ s * ∑ x, ∑ y, (∏ t, T (x t) (y t) (z t)) * (f x * g y) := by
  unfold bilin kron
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [rotate_sums]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have aux (u v w m n : ℤ) : u * (v * m * (w * n)) = u * (v * w) * (m * n) := by ac_rfl
  simp_rw [aux, ← Finset.sum_mul]
  have coeff : (∑ r : Fin s → R, (∏ t, c (z t) (r t)) *
      ((∏ t, a (r t) (x t)) * ∏ t, b (r t) (y t))) =
      D ^ s * ∏ t, T (x t) (y t) (z t) := by
    calc
      _ = ∏ t, ∑ r, c (z t) r * (a r (x t) * b r (y t)) := by
        rw [Fintype.prod_sum]
        simp only [Finset.prod_mul_distrib]
      _ = _ := by simp only [h, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
  rw [coeff, mul_assoc]

variable [Fintype C] [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty R]
    {I : Type} {n s : I → ℕ} {e : I → Val}

theorem bilin_ok (f : ∀ i, (Fin (s i) → A) → ℤ) (g : ∀ i, (Fin (s i) → B) → ℤ)
    (hs : Short n s) (fs : FastN n e s) (hf : Fast n e (fun i => tabZ (f i)))
    (hg : Fast n e (fun i => tabZ (g i))) :
    Can n e (fun i => bilinCost A B C R (s i)) (fun i => tabZ (bilin a b c (f i) (g i))) := by
  let cost (i : I) := bilinCost A B C R (s i)
  let F (i : I) := kron a (f i)
  let G (i : I) := kron b (g i)
  let H (i : I) (r : Fin (s i) → R) := F i r * G i r
  have fa : Can n e cost (fun i => tabZ (F i)) := by
    apply (kron_ok a f hs fs hf).le
    intro i
    unfold cost bilinCost
    exact max_le (le_max_of_le_left (le_max_left ..)) (le_max_of_le_right (le_max_right ..))
  have fb : Can n e cost (fun i => tabZ (G i)) := by
    apply (kron_ok b g hs fs hg).le
    intro i
    unfold cost bilinCost
    exact max_le (le_max_of_le_left (le_max_right ..)) (le_max_of_le_right (le_max_right ..))
  let env (i : I) := Val.pair (e i) (.pair (tabZ (F i)) (tabZ (G i)))
  have fs' : FastN n env s := Fast.comp (Can.fst _ _) fs
  have fF : Fast n env (fun i => tabZ (F i)) := Fast.fst (Can.snd _ _)
  have fG : Fast n env (fun i => tabZ (G i)) := Fast.snd (Can.snd _ _)
  have product : Can n env cost (fun i => tabZ (H i)) := by
    refine (tabZ_ok H hs fs' ?_).le fun i => le_max_of_le_right (le_max_right ..)
    intro J p d x he hx
    have fl : FastN (n ∘ p) d (s ∘ p) := pullFast p he fs'
    exact (tabZ_get (f := fun j => F (p j)) (hs.comp p) fl (pullFast p he fF) hx).mul
      (tabZ_get (f := fun j => G (p j)) (hs.comp p) fl (pullFast p he fG) hx)
  apply serial (keep (parallel fa fb))
  apply serial (keep product)
  apply (kron_ok c H hs (Fast.comp (Can.fst _ _) fs') (Can.snd _ _)).le
  intro i
  unfold cost bilinCost
  rw [max_comm (Fintype.card R ^ s i)]
  exact le_max_right ..

theorem bilin_scaled_ok (D : ℤ) (T : A → B → C → ℤ)
    (h : ∀ x y z, (∑ r, c z r * (a r x * b r y)) = D * T x y z)
    (f : ∀ i, (Fin (s i) → A) → ℤ) (g : ∀ i, (Fin (s i) → B) → ℤ)
    (hs : Short n s) (fs : FastN n e s) (hf : Fast n e (fun i => tabZ (f i)))
    (hg : Fast n e (fun i => tabZ (g i))) :
    Can n e (fun i => bilinCost A B C R (s i)) (fun i => tabZ (fun z : Fin (s i) → C =>
      D ^ s i * ∑ x, ∑ y, (∏ t, T (x t) (y t) (z t)) * (f i x * g i y))) := by
  apply (bilin_ok a b c f g hs fs hf hg).congr
  intro i
  exact congrArg tabZ (funext (bilin_eq a b c D T h (f i) (g i)))

end Boost.Offset
