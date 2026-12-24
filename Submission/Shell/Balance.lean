/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Board

noncomputable section
open scoped Classical
namespace Boost.Shell
open Offset Finset

variable {J k s : ℕ}

private def earlier (r : Wrd (Fin (J+1)) s) (a b : Fin s) : Prop :=
  (r a).val < (r b).val ∨ ((r a).val = (r b).val ∧ a.val < b.val)

private def predecessors (r : Wrd (Fin (J+1)) s) (a : Fin s) : Finset (Fin s) :=
  univ.filter fun b => earlier r b a

private theorem mem_predecessors (r : Wrd (Fin (J+1)) s) (a b : Fin s) :
    b ∈ predecessors r a ↔ earlier r b a := by simp [predecessors]

private theorem not_predecessor (r : Wrd (Fin (J+1)) s) (a : Fin s) :
    a ∉ predecessors r a := by simp [mem_predecessors, earlier]

private def position (r : Wrd (Fin (J+1)) s) (a : Fin s) : Fin s :=
  ⟨(predecessors r a).card, by
    have h : predecessors r a ⊂ univ :=
      ⟨subset_univ _, fun h => not_predecessor r a (h (mem_univ _))⟩
    simpa using card_lt_card h⟩

private theorem position_lt {r : Wrd (Fin (J+1)) s} {a b : Fin s} (h : earlier r a b) :
    position r a < position r b := by
  apply card_lt_card (s := predecessors r a) (t := predecessors r b)
  refine ⟨?_, fun sub => not_predecessor r a (sub ((mem_predecessors r b a).2 h))⟩
  intro c hc
  rw [mem_predecessors] at hc ⊢
  unfold earlier at *
  omega

private theorem position_injective (r : Wrd (Fin (J+1)) s) : Function.Injective (position r) := by
  intro a b hab
  have hn : ¬earlier r a b := fun h => (position_lt h).ne hab
  have hm : ¬earlier r b a := fun h => (position_lt h).ne hab.symm
  unfold earlier at hn hm
  omega

def perm (r : Wrd (Fin (J+1)) s) : Fin s ≃ Fin s :=
  (Equiv.ofBijective (position r) (Finite.injective_iff_bijective.mp (position_injective r))).symm

theorem perm_sorted (r : Wrd (Fin (J+1)) s) {a b : Fin s} (h : a ≤ b) :
    (r (perm r a)).val < (r (perm r b)).val ∨
      ((r (perm r a)).val = (r (perm r b)).val ∧ perm r a ≤ perm r b) := by
  have hn : ¬earlier r (perm r b) (perm r a) := by
    intro hab
    have hl : (perm r).symm (perm r b) < (perm r).symm (perm r a) := position_lt hab
    exact (not_lt_of_ge h) (by simpa using hl)
  unfold earlier at hn
  omega

private theorem column_le (r : Wrd (Fin (J+1)) (k*s)) (i l : Fin s) :
    (∑ j : Fin k, (J - (r (perm r (finProdFinEquiv (j,i)))).val)) ≤
    (∑ j : Fin k, (J - (r (perm r (finProdFinEquiv (j,l)))).val)) + J := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun j : Fin (m+1) =>
      J - (r (perm r (finProdFinEquiv (j,l)))).val)]
    rw [Nat.add_comm _ J]
    refine Nat.add_le_add (Nat.sub_le ..) (le_trans (sum_le_sum ?_) (Nat.le_add_right ..))
    intro j _
    have h : finProdFinEquiv (j.castSucc,l) ≤ finProdFinEquiv (j.succ,i) := by
      change l.val + s * j.val ≤ i.val + s * (j.val + 1)
      rw [Nat.mul_succ]
      omega
    exact Nat.sub_le_sub_left ((perm_sorted r h).elim Nat.le_of_lt (fun he => he.1.le)) J

theorem balanced (r : Wrd (Fin (J+1)) (k*s)) (b : ℕ) (h : degree r ≤ b*(k*s)) (i : Fin s) :
    (∑ j : Fin k, (J - (r (perm r (finProdFinEquiv (j,i)))).val)) ≤ b*k + J := by
  let col (l : Fin s) := ∑ j : Fin k, (J - (r (perm r (finProdFinEquiv (j,l)))).val)
  have total : ∑ l, col l = degree r := by
    unfold degree
    rw [← Equiv.sum_comp (perm r), ← Equiv.sum_comp finProdFinEquiv,
      Fintype.sum_prod_type_right]
  apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_of_lt i.isLt)
  calc
    s * col i = ∑ _l : Fin s, col i := by simp
    _ ≤ ∑ l : Fin s, (col l + J) := sum_le_sum fun l _ => column_le r i l
    _ = degree r + s * J := by rw [sum_add_distrib, total]; simp
    _ ≤ b * (k*s) + s * J := Nat.add_le_add_right h _
    _ = s * (b*k + J) := by rw [Nat.mul_add, ← Nat.mul_assoc b, Nat.mul_comm (b*k)]

section Fast

variable {I A : Type} [Fintype A] {n s : I → ℕ} {e : I → Val}
  {r : ∀ i, Wrd (Fin (J+1)) (s i)} {x : ∀ i, Wrd A (s i)}

private theorem fast_sum_nat (hs : Short n s) (fs : FastN n e s) (w : ∀ i, Fin (s i) → ℕ)
    (fw : FastN (n ∘ Sigma.fst) (ext e s) (fun z => w z.1 z.2)) :
    FastN n e (fun i => ∑ j, w i j) := by
  apply ((Can.sum hs.poly fs (fun i j => (w i j : ℤ)) fw.cast).fast hs.slow).congr
  intro i
  simp [Val.nat]

private theorem fast_position (hs : Short n s) (fs : FastN n e s) (fr : FastV n e r)
    (a : ∀ i, Fin (s i)) (fa : FastN n e (fun i => (a i).val)) :
    FastN n e (fun i => ((perm (r i)).symm (a i)).val) := by
  change FastN n e (fun i => (predecessors (r i) (a i)).card)
  simp_rw [predecessors, card_filter]
  apply fast_sum_nat hs fs
  have rv : FastV (n ∘ Sigma.fst) (ext e s) (s := s ∘ Sigma.fst)
      (fun z => r z.1) := Fast.extend fr s
  have rb := rv.get (fun z => z.2) FastN.idx (hs.poly.comp Sigma.fst)
  have ra := rv.get (fun z => a z.1) (Fast.extend fa s) (hs.poly.comp Sigma.fst)
  have lt := (rb.zip ra Prod.mk).test (fun p => p.1.val < p.2.val)
  have eq := (rb.zip ra Prod.mk).test (fun p => p.1.val = p.2.val)
  have idx : FastP (n ∘ Sigma.fst) (ext e s) (fun z => z.2.val < (a z.1).val) :=
    FastN.lt FastN.idx (Fast.extend fa s)
      ((hs.poly.comp Sigma.fst).mono fun z => z.2.isLt.le)
      ((hs.poly.comp Sigma.fst).mono fun z => (a z.1).isLt.le)
  have test : FastP (n ∘ Sigma.fst) (ext e s) (fun z => earlier (r z.1) z.2 (a z.1)) :=
    lt.or (eq.and idx)
  exact test.iteN (.const 1) (.const 0)

private theorem fast_select (hs : Short n s) (fs : FastN n e s) (fr : FastV n e r)
    (a : ∀ i, Fin (s i)) (fa : FastN n e (fun i => (a i).val)) :
    FastN n e (fun i => (perm (r i) (a i)).val) := by
  let w (i : I) (j : Fin (s i)) := if ((perm (r i)).symm j).val = (a i).val then j.val else 0
  have he (i : I) : ∑ j, w i j = (perm (r i) (a i)).val := by
    simp [w, Fin.val_inj, Equiv.symm_apply_eq]
  simp_rw [← he]
  apply fast_sum_nat hs fs w
  have rv : FastV (n ∘ Sigma.fst) (ext e s) (s := s ∘ Sigma.fst)
      (fun z => r z.1) := Fast.extend fr s
  have fp := fast_position (hs.comp Sigma.fst) (Fast.extend fs s) rv (fun z => z.2) FastN.idx
  have eq := FastN.eq fp (b := fun z : Idx s => (a z.1).val) (Fast.extend fa s)
    ((hs.poly.comp Sigma.fst).mono fun z => ((perm (r z.1)).symm z.2).isLt.le)
    ((hs.poly.comp Sigma.fst).mono fun z => (a z.1).isLt.le)
  exact eq.iteN FastN.idx (.const 0)

theorem fast_perm (hs : Short n s) (fs : FastN n e s) (fr : FastV n e r) (fx : FastV n e x) :
    FastV n e (fun i => x i ∘ perm (r i)) := by
  apply FastV.tab fs hs.slow
  have xv : FastV (n ∘ Sigma.fst) (ext e s) (s := s ∘ Sigma.fst)
      (fun z => x z.1) := Fast.extend fx s
  refine xv.get (fun z => perm (r z.1) z.2) ?_ (hs.poly.comp Sigma.fst)
  exact fast_select (r := fun z : Idx s => r z.1) (hs.comp Sigma.fst) (Fast.extend fs s)
    (Fast.extend fr s) (fun z => z.2) FastN.idx

theorem fast_perm_symm (hs : Short n s) (fs : FastN n e s) (fr : FastV n e r) (fx : FastV n e x) :
    FastV n e (fun i => x i ∘ (perm (r i)).symm) := by
  apply FastV.tab fs hs.slow
  have xv : FastV (n ∘ Sigma.fst) (ext e s) (s := s ∘ Sigma.fst)
      (fun z => x z.1) := Fast.extend fx s
  refine xv.get (fun z => (perm (r z.1)).symm z.2) ?_ (hs.poly.comp Sigma.fst)
  exact fast_position (r := fun z : Idx s => r z.1) (hs.comp Sigma.fst) (Fast.extend fs s)
    (Fast.extend fr s) (fun z => z.2) FastN.idx

end Fast
end Boost.Shell
