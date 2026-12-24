/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.Words
import Submission.Offset.Kron

noncomputable section
open scoped Classical
open Finset
namespace Boost.Offset
open Tensor

variable {A B I : Type} [Fintype A] [Fintype B]

def scat {m s : ℕ} (key : Fin m → Wrd A s → Wrd B s) (wt : Fin m → Wrd A s → ℤ)
    (y : Wrd B s) := ∑ r, ∑ z, if key r z = y then wt r z else 0

def grid (A : Type) [Fintype A] (m s : ℕ) :
    Fin (m * Fintype.card A ^ s) ≃ Fin m × Wrd A s :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (Radix.all _))

variable {n s m : I → ℕ} {e : I → Val}

theorem grid_fast (A : Type) [Fintype A] (hs : Short n s) (fs : FastN n e s)
    (pm : Poly n m) (x : ∀ i, Fin (m i * Fintype.card A ^ s i))
    (fx : FastN n e (fun i => (x i).val)) :
    FastN n e (fun i => (grid A (m i) (s i) (x i)).1.val) ∧
    FastV n e (fun i => (grid A (m i) (s i) (x i)).2) := by
  have pv := hs.pow (Fintype.card A)
  have px : Poly n (fun i => (x i).val) := (pm.mul pv).mono fun i => (x i).isLt.le
  have fv := FastN.pow (.const (Fintype.card A)) fs hs.slow
  exact ⟨fx.div fv px pv, Radix.all_fast hs fs (k := fun i => (finProdFinEquiv.symm (x i)).2)
    (fx.mod fv px pv)⟩

def KeysOK (n : I → ℕ) (e : I → Val) {m s : I → ℕ}
    (key : ∀ i, Fin (m i) → Wrd A (s i) → Wrd B (s i)) : Prop :=
  ∀ ⦃J : Type⦄ (p : J → I) {d : J → Val} (r : ∀ j, Fin (m (p j))) (z : ∀ j, Wrd A (s (p j))),
    Fast (n ∘ p) d (e ∘ p) → FastN (n ∘ p) d (fun j => (r j).val) → FastV (n ∘ p) d z →
    FastV (n ∘ p) d (fun j => key (p j) (r j) (z j))

set_option maxHeartbeats 1000000 in
theorem scat_ok (key : ∀ i, Fin (m i) → Wrd A (s i) → Wrd B (s i))
    (wt : ∀ i, Fin (m i) → Wrd A (s i) → ℤ) (hs : Short n s) (fs : FastN n e s)
    (pm : Poly n m) (fm : FastN n e m) (fk : KeysOK n e key) (fw : AnswersOK n e wt) :
    Can n e (fun i => m i * Fintype.card A ^ s i + Fintype.card B ^ s i)
      (fun i => tabZ (scat (key i) (wt i))) := by
  let len (i : I) := m i * Fintype.card A ^ s i
  let g (i : I) := grid A (m i) (s i)
  let k (i : I) (u : Fin (len i)) := Radix.code (key i (g i u).1 (g i u).2)
  let v (i : I) (u : Fin (len i)) := wt i (g i u).1 (g i u).2
  have first : Can n e len (fun i => .hist (k i) (v i)) := by
    refine Can.histFast (pm.mul (hs.pow (Fintype.card A))) (fm.mul (FastN.pow (.const _) fs hs.slow))
      k v ?_ ?_
    · exact ((hs.pow (Fintype.card B)).comp Sigma.fst).mono fun j =>
        ((Radix.all (s j.1)).symm (key j.1 (g j.1 j.2).1 (g j.1 j.2).2)).isLt.le
    obtain ⟨fr,fz⟩ := grid_fast A (hs.comp Sigma.fst) (Fast.extend fs len) (pm.comp Sigma.fst)
      (fun j => j.2) FastN.idx
    exact Fast.pair (Radix.code_fast (hs.comp Sigma.fst) (Fast.extend fs len)
      (fk Sigma.fst _ _ (Can.fst _ _) fr fz)) (fw Sigma.fst _ _ (Can.fst _ _) fr fz)
  refine Can.comp (keep first) (tabZ_ok _ hs (Fast.comp (Can.fst _ _) fs) ?_)
  intro J p d y he hy
  let idx (j : J) := Radix.code (y j)
  have fi := Radix.code_fast (hs.comp p) (pullFast p he.fst fs) hy
  have pi : Poly (n ∘ p) idx := ((hs.pow (Fintype.card B)).comp p).mono fun j =>
    ((Radix.all (s (p j))).symm (y j)).isLt.le
  let arr (j : J) (a : ℕ) := Val.num (∑ u, if k (p j) u = a then v (p j) u else 0)
  apply (Fast.read (arr := arr) he.snd fi pi).congr
  intro j
  simp only [arr,k,v,Radix.code_injective.eq_iff,scat]
  rw [← Fintype.sum_prod_type']
  exact congrArg Val.num ((g (p j)).sum_comp (fun x =>
    if key (p j) x.1 x.2 = y j then wt (p j) x.1 x.2 else 0))

end Boost.Offset
