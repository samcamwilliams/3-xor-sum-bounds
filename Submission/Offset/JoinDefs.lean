/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Radix

noncomputable section
open scoped Classical
namespace Boost.Offset
open Finset

variable {a : ℕ}

def groupSize (x : Fin a → ℕ) (k : ℕ) : ℕ := ∑ u, if x u = k then 1 else 0

def groupRank (x : Fin a → ℕ) (u : Fin a) : ℕ :=
  ∑ v, if x v = x u ∧ v.val < u.val then 1 else 0

theorem groupSize_le (x : Fin a → ℕ) (k : ℕ) : groupSize x k ≤ a := by
  calc
    _ ≤ ∑ _ : Fin a, 1 := sum_le_sum fun v _ => by split <;> simp
    _ = _ := by simp

theorem groupRank_lt (x : Fin a → ℕ) (u : Fin a) : groupRank x u < groupSize x (x u) := by
  apply sum_lt_sum
  · intro v _; split_ifs <;> simp_all
  · exact ⟨u,mem_univ _,by simp⟩

theorem groupRank_strict (x : Fin a → ℕ) {u v : Fin a} (he : x u = x v) (hl : u < v) :
    groupRank x u < groupRank x v := by
  unfold groupRank
  rw [he]
  apply sum_lt_sum
  · intro w _
    have : u.val < v.val := hl
    split_ifs <;> simp_all; omega
  · exact ⟨u,mem_univ _,by simp [he, show u.val < v.val from hl]⟩

theorem groupSize_card (x : Fin a → ℕ) (k : ℕ) :
    groupSize x k = Fintype.card {u // x u = k} := by
  simp [groupSize, Fintype.card_subtype]

def groupIndex (x : Fin a → ℕ) (k : ℕ) : {u // x u = k} ≃ Fin (groupSize x k) :=
  Equiv.ofBijective (fun u => ⟨groupRank x u.val, by simpa only [u.property] using groupRank_lt x u.val⟩) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by simp [groupSize_card]⟩
    intro u v huv
    have h : groupRank x u.val = groupRank x v.val := congrArg Fin.val huv
    have he := u.property.trans v.property.symm
    rcases lt_trichotomy u.val v.val with hl|hl|hl
    · exact ((groupRank_strict x he hl).ne h).elim
    · exact Subtype.ext hl
    · exact ((groupRank_strict x he.symm hl).ne h.symm).elim)

@[simp] theorem groupIndex_val (x : Fin a → ℕ) (k : ℕ) (u : {u // x u = k}) :
    (groupIndex x k u).val = groupRank x u.val := rfl

structure GroupOK {I : Type} (n : I → ℕ) (D : I → Val) {a : I → ℕ}
    (x : ∀ i, Fin (a i) → ℕ) : Prop where
  size {J : Type} {env : J → Val} (p : J → I) (hd : Fast (n ∘ p) env (D ∘ p))
    {k : J → ℕ} (fk : FastN (n ∘ p) env k) (pk : Poly (n ∘ p) k) :
    FastN (n ∘ p) env (fun j => groupSize (x (p j)) (k j))
  rank {J : Type} {env : J → Val} (p : J → I) (hd : Fast (n ∘ p) env (D ∘ p))
    (u : ∀ j, Fin (a (p j))) (fu : FastN (n ∘ p) env (fun j => (u j).val)) :
    FastN (n ∘ p) env (fun j => groupRank (x (p j)) (u j))
  lookup {J : Type} {env : J → Val} (p : J → I) (hd : Fast (n ∘ p) env (D ∘ p))
    {k : J → ℕ} (fk : FastN (n ∘ p) env k) (pk : Poly (n ∘ p) k)
    (r : ∀ j, Fin (groupSize (x (p j)) (k j)))
    (fr : FastN (n ∘ p) env (fun j => (r j).val)) :
    FastN (n ∘ p) env (fun j => ((groupIndex (x (p j)) (k j)).symm (r j)).val.val)

def GroupBuild : Prop := ∀ {I : Type} {n a : I → ℕ} {e : I → Val}
    (x : ∀ i, Fin (a i) → ℕ) (_ : FastN n e a) (_ : Poly n a)
    (_ : FastN (n ∘ Sigma.fst) (ext e a) (fun j => x j.1 j.2))
    (_ : Poly (n ∘ Sigma.fst) (fun j : Idx a => x j.1 j.2)),
    ∃ D : I → Val, Can n e a D ∧ GroupOK n D x

end Boost.Offset
