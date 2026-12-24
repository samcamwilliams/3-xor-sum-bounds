/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Plans

noncomputable section
open scoped Classical
namespace Boost.Shell
open Offset

def bundle {A : Type} (k s : ℕ) : Wrd A (k*s) ≃ Wrd (Wrd A k) s where
  toFun x i j := x (finProdFinEquiv (j,i))
  invFun x i := x (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1
  left_inv x := by
    funext i
    exact congrArg x (finProdFinEquiv.apply_symm_apply i)
  right_inv x := by funext i j; simp

variable {I A : Type} [Fintype A] {n s : I → ℕ} {e : I → Val} {k : ℕ}

private theorem fast_letter (x : I → Wrd A k)
    (hx : ∀ t, FastF n e (fun i => x i t)) : FastF n e x := by
  induction k with
  | zero =>
    apply (FastF.const (Fin.elim0 : Fin 0 → A)).congr
    intro i
    exact congrArg item (funext fun t => Fin.elim0 t)
  | succ k ih =>
    have tail := ih (fun i t => x i t.succ) (fun t => hx t.succ)
    apply ((hx 0).zip tail (fun a y => (Fin.cons a y : Fin (k+1) → A))).congr
    intro i
    apply congrArg item
    funext t
    cases t using Fin.cases <;> simp

theorem fast_bundle (hk : 0 < k) (hs : Short n s) (fs : FastN n e s)
    {x : ∀ i, Wrd A (k*s i)} (fx : FastV n e x) :
    FastV n e (fun i => bundle k (s i) (x i)) := by
  apply FastV.tab fs hs.slow
  apply fast_letter
  intro t
  have hv : FastV (n ∘ Sigma.fst) (ext e s) (s := (fun i => k*s i) ∘ Sigma.fst)
      (fun z => x z.1) := Fast.extend fx s
  exact hv.get (fun z => finProdFinEquiv (t,z.2))
    (FastN.idx.add (FastN.mul (Fast.extend fs s) (.const t.val))) ((hs.mul k).poly.comp Sigma.fst)

theorem fast_unbundle (hk : 0 < k) (hs : Short n s) (fs : FastN n e s)
    {x : ∀ i, Wrd (Wrd A k) (s i)} (fx : FastV n e x) :
    FastV n e (fun i => (bundle k (s i)).symm (x i)) := by
  let l (i : I) := k*s i
  let pos (j : Idx l) : Fin k × Fin (s j.1) := finProdFinEquiv.symm j.2
  have fk : FastN (n ∘ Sigma.fst) (ext e l) (fun j => (pos j).1.val) :=
    FastN.div FastN.idx (Fast.extend fs l) (hs.mul k).poly.index (hs.poly.comp Sigma.fst)
  have fj : FastN (n ∘ Sigma.fst) (ext e l) (fun j => (pos j).2.val) :=
    FastN.mod FastN.idx (Fast.extend fs l) (hs.mul k).poly.index (hs.poly.comp Sigma.fst)
  have hv : FastV (n ∘ Sigma.fst) (ext e l) (s := s ∘ Sigma.fst) (fun j => x j.1) := Fast.extend fx l
  have fv := hv.get (fun j => (pos j).2) fj (hs.poly.comp Sigma.fst)
  apply FastV.tab ((FastN.const k).mul fs) (hs.mul k).slow
  let get (t : ℕ) (z : Wrd A k) := if h : t < k then z ⟨t,h⟩ else z ⟨0,hk⟩
  refine (fk.table (fun j => (pos j).1.isLt)
    (fun j t => item (get t (x j.1 (pos j).2))) (fun t => fv.map (get t))).congr ?_
  intro j
  simp only [get,dif_pos (pos j).1.isLt]
  rfl

end Boost.Shell
