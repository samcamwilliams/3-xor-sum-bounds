/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Graph
import Submission.Shell.Bundle
import Submission.Shell.Balance

noncomputable section
open scoped Classical
namespace Boost.Shell.Graph
open Joint Offset Tensor

variable {G E C O A : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup C]
  {f d h t o J k s b : ℕ} {B : Board G E f d h t o} {L : Flag h J}
  (P : Panel B L b k O) (a : Wrd (Fin (J+1)) (k*s))

def route : Wrd A (k*s) ≃ Wrd (Wrd A k) s where
  toFun x := bundle k s (x ∘ perm a)
  invFun x := (bundle k s).symm x ∘ (perm a).symm
  left_inv x := by simp [Function.comp_assoc]
  right_inv x := by simp [Function.comp_assoc]

theorem route_forall (q : Fin (k*s) → Prop) :
    (∀ i j, route a q i j) ↔ ∀ j, q j := by
  constructor
  · intro all j
    obtain ⟨m,rfl⟩ := (perm a).surjective j
    obtain ⟨⟨l,i⟩,rfl⟩ := (finProdFinEquiv (m := k) (n := s)).surjective m
    exact all i l
  exact fun all i j => all _

def outKey (D : Jobs G E C (k*s)) (S : Trip G E (k*s) →+ Wrd C (k*s))
    (u : Trip G E (k*s)) : Wrd (O × Wrd C k) s :=
  fun i => (P.key (route a a i) (route a u i),route a (target D S u) i)

abbrev Line (G E C : Type) (k s : ℕ) := Wrd (Wrd (Port G E C) k) s

def line (D : Jobs G E C (k*s)) (S : Trip G E (k*s) →+ Wrd C (k*s))
    (l : Bool) (x : Line G E C k s) := val D S l ((route a).symm x)

variable (D : Jobs G E C (k*s)) (S : Trip G E (k*s) →+ Wrd C (k*s))

theorem routed (ha : degree a ≤ (b+1)*(k*s)) (u : Trip G E (k*s)) (x y : Input G E C (k*s)) :
    (∏ i, gate P.accept (route a x i) (route a y i) (outKey P a D S u i)) =
      cell B D S L a u x y := by
  let q (j : Fin (k*s)) := B.atSlot L (a j) (point x y j) = B.atSlot L (a j) (u j)
  let m (i : Fin s) := P.accept (route a (point x y) i) (P.key (route a a i) (route a u i))
  have hm : (∀ i, m i) ↔ ∀ j, q j := by
    rw [← route_forall a q]
    apply forall_congr'
    intro i
    exact P.spec (route a a i) (balanced a (b+1) ha i) _ _
  have hc : (∀ i, route a (c x + c y) i = route a (target D S u) i) ↔ c x + c y = target D S u :=
    (funext_iff.symm).trans (route a).injective.eq_iff
  let z (i : Fin s) := route a (c x + c y) i = route a (target D S u) i
  have eq : (∀ i, m i ∧ z i) ↔ (∀ j, q j) ∧ c x + c y = target D S u := by
    rw [forall_and,hm]; exact and_congr_right fun _ => hc
  classical
  have gate_at (i : Fin s) : gate P.accept (route a x i) (route a y i) (outKey P a D S u i) =
      if m i ∧ z i then 1 else 0 := by
    unfold gate
    exact if_congr Iff.rfl rfl rfl
  simp_rw [gate_at]
  rw [Fintype.prod_ite_zero,Finset.prod_const_one,cell]
  by_cases hm : ∀ i, m i ∧ z i
  · rw [if_pos hm,if_pos (eq.mp hm)]
  · rw [if_neg hm,if_neg (mt eq.mpr hm)]

variable [Fintype G] [Fintype E] [Fintype C]

theorem routed_table (ha : degree a ≤ (b+1)*(k*s)) (u : Trip G E (k*s)) :
    (∑ x, ∑ y, (∏ i, gate P.accept (x i) (y i) (outKey P a D S u i)) *
      (line a D S true x * line a D S false y)) = box B D S L a u := by
  rw [← contraction,← Equiv.sum_comp (route (A := Port G E C) a)]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp (route (A := Port G E C) a)]
  apply Finset.sum_congr rfl
  intro y _
  rw [routed P a D S ha]
  simp only [line,Equiv.symm_apply_apply]

theorem gate_one : ∃ x y z, gate (C := C) P.accept x y z = 1 := by
  let r : Wrd (Fin (J+1)) k := fun _ => Fin.last J
  have hr : degree r ≤ (b+1)*k + J := by simp [degree,r]
  have hu := (P.spec r hr 0 0).mpr (fun _ => rfl)
  refine ⟨0,0,(P.key r 0,0),if_pos ⟨?_,?_⟩⟩
  · simp only [Pi.zero_apply,Prod.fst_zero,Prod.snd_zero,sub_zero]
    convert hu using 1
    funext j; rfl
  · funext i; simp

end Boost.Shell.Graph
