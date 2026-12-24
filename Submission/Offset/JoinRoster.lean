/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.JoinGroup

noncomputable section
open scoped Classical
namespace Boost.Offset
open Finset

variable {a : ℕ}

abbrev FlatIdx (d : Fin a → ℕ) := Σ u, Fin (d u)

namespace Join

def before (d : Fin a → ℕ) (q : ℕ) := ∑ u, if u.val < q then d u else 0

theorem before_mono (d : Fin a → ℕ) : Monotone (before d) := by
  intro p q hpq
  apply sum_le_sum
  intro u _
  split_ifs <;> omega

theorem before_le (d : Fin a → ℕ) (q : ℕ) : before d q ≤ ∑ u, d u := by
  apply sum_le_sum
  intro u _; split <;> omega

theorem before_end (d : Fin a → ℕ) : before d a = ∑ u, d u := by
  simp [before]

theorem before_succ (d : Fin a → ℕ) (u : Fin a) :
    before d (u.val + 1) = before d u.val + d u := by
  calc
    _ = ∑ v : Fin a, ((if v.val < u.val then d v else 0) + if v = u then d u else 0) := by
      apply sum_congr rfl
      intro v _
      by_cases h : v = u
      · simp [h]
      · have : v.val ≠ u.val := mt Fin.ext h
        split_ifs <;> omega
    _ = _ := by simp [sum_add_distrib, before]

def ends (d : Fin a → ℕ) (u : Fin a) := before d (u.val + 1)

def owner (d : Fin a → ℕ) (r : ℕ) := ∑ v, if ends d v < r + 1 then 1 else 0

theorem owner_eq (d : Fin a → ℕ) (u : Fin a) (v : Fin (d u)) :
    owner d (before d u.val + v.val) = u.val := by
  unfold owner
  rw [← card_filter]
  refine Eq.trans (congrArg Finset.card ?_) (Fin.card_Iio u)
  ext w
  rw [Finset.mem_filter, Finset.mem_Iio, and_iff_right (mem_univ _)]
  unfold ends
  constructor
  · intro h
    by_contra! hn
    have hl := before_mono d (show u.val + 1 ≤ w.val + 1 by omega)
    rw [before_succ d u] at hl
    omega
  · intro h
    have hl := before_mono d (show w.val + 1 ≤ u.val from h)
    omega

def flatPos (d : Fin a → ℕ) (z : FlatIdx d) : Fin (∑ u, d u) :=
  ⟨before d z.1.val + z.2.val, by
    have h := before_le d (z.1.val + 1)
    rw [before_succ] at h
    exact (Nat.add_lt_add_left z.2.isLt _).trans_le h⟩

theorem flatPos_injective (d : Fin a → ℕ) : Function.Injective (flatPos d) := by
  rintro ⟨u,v⟩ ⟨u',v'⟩ h
  have he : before d u.val + v.val = before d u'.val + v'.val := congrArg Fin.val h
  have hu : u = u' := Fin.ext (by rw [← owner_eq d u v, he, owner_eq])
  subst u'
  have hv : v = v' := Fin.ext (Nat.add_left_cancel he)
  subst v'; rfl

end Join

open Join

def roster (d : Fin a → ℕ) : FlatIdx d ≃ Fin (∑ u, d u) :=
  Equiv.ofBijective (flatPos d) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨flatPos_injective d, by simp [FlatIdx, Fintype.card_sigma]⟩)

theorem roster_first (d : Fin a → ℕ) (r : Fin (∑ u, d u)) :
    ((roster d).symm r).1.val = owner d r.val := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (roster d).surjective r
  rw [Equiv.symm_apply_apply]
  exact (owner_eq d u v).symm

theorem roster_second (d : Fin a → ℕ) (r : Fin (∑ u, d u)) :
    ((roster d).symm r).2.val = r.val - before d ((roster d).symm r).1.val := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (roster d).surjective r
  rw [Equiv.symm_apply_apply]
  exact (Nat.add_sub_cancel_left _ _).symm

structure FlatOK {I : Type} (n : I → ℕ) (D : I → Val) {a : I → ℕ}
    (d : ∀ i, Fin (a i) → ℕ) : Prop where
  size : FastN n D (fun i => ∑ u, d i u)
  first {J : Type} {env : J → Val} (p : J → I) (hd : Fast (n ∘ p) env (D ∘ p))
    (r : ∀ j, Fin (∑ u, d (p j) u)) (fr : FastN (n ∘ p) env (fun j => (r j).val)) :
    FastN (n ∘ p) env (fun j => ((roster (d (p j))).symm (r j)).1.val)
  second {J : Type} {env : J → Val} (p : J → I) (hd : Fast (n ∘ p) env (D ∘ p))
    (r : ∀ j, Fin (∑ u, d (p j) u)) (fr : FastN (n ∘ p) env (fun j => (r j).val)) :
    FastN (n ∘ p) env (fun j => ((roster (d (p j))).symm (r j)).2.val)

theorem flat_poly {I : Type} {n a : I → ℕ} (d : ∀ i, Fin (a i) → ℕ) (pa : Poly n a)
    (pd : Poly (n ∘ Sigma.fst) (fun j : Idx a => d j.1 j.2)) :
    Poly n (fun i => ∑ u, d i u) := by
  obtain ⟨c,hc⟩ := pd
  apply (pa.mul (show Poly n (fun i => (n i + 2)^c) from ⟨c,fun _ => le_rfl⟩)).mono
  intro i
  calc
    _ ≤ ∑ _ : Fin (a i), (n i + 2)^c := sum_le_sum fun u _ => hc ⟨i,u⟩
    _ = _ := by simp

end Boost.Offset
