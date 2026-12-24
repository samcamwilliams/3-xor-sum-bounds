/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Paint.Core
import Submission.Offset.KronBilin
import Submission.Offset.AddRank

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Paint
open Joint Offset Tensor Shell Turn Pocket Strip
open Mid (Bits)

variable {X I : Type} [AddCommGroup X] [Fintype X] {r h : ℕ}

def addition (X : Type) [AddCommGroup X] (r : ℕ) :=
  Cheap (fun x y z : X => if x+y=z then 1 else 0) r

theorem binary : addition (ZMod 2) 2 := by
  let χ (i : Fin 2) (x : ZMod 2) : ℤ := if i = 0 ∨ x = 0 then 1 else -1
  refine ⟨2,by decide,χ,χ,fun x i => χ i x,?_⟩
  intro x y z
  rw [Fin.sum_univ_two]
  have hh (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
  rcases hh x with rfl|rfl <;> rcases hh y with rfl|rfl <;> rcases hh z with rfl|rfl <;>
    simp [χ,show (1:ZMod 2)+1=0 by decide]

theorem binaryRank (h : ℕ) : addition (Bits h) (2^h) := by
  unfold addition at *
  have rank : Cheap (fun x y z : ZMod 2 => if x+y=z then 1 else 0) 2 := by
    have H := binary
    unfold addition at H
    convert H using 1; funext x y z; congr 1
  have h₁ := Cheap.pow rank h
  convert h₁ using 1
  funext x y z
  rw [Fintype.prod_ite_zero,Finset.prod_const_one]
  by_cases he : ∀ i, x i + y i = z i <;> simp [funext_iff,he]

def mix {m : ℕ} (f g : Wrd X m → ℤ) (z : Wrd X m) := ∑ x, f x * g (z-x)

theorem mix_bound {m : ℕ} (f g : Wrd X m → ℤ) (z : Wrd X m) (a b : ℕ)
    (hf : ∀ x, (f x).natAbs ≤ a) (hg : ∀ x, (g x).natAbs ≤ b) :
    (mix f g z).natAbs ≤ card X^m * (a*b) := by
  refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => a*b) ?_).trans ?_)
  · intro x _; rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hf x) (hg _)
  · simp [Wrd]

theorem mix_can {n s a b : I → ℕ} {env : I → Val}
    (hc : addition X r) (hr : card X ≤ r) (hs : Short n s) (fs : FastN n env s)
    (f g : ∀ i, Wrd X (s i) → ℤ) (pa : Poly n a) (pb : Poly n b)
    (hf : ∀ i x, (f i x).natAbs ≤ a i) (hg : ∀ i x, (g i x).natAbs ≤ b i)
    (cf : Can n env (fun i => r^s i) (fun i => tabZ (f i)))
    (cg : Can n env (fun i => r^s i) (fun i => tabZ (g i))) :
    Can n env (fun i => r^s i) (fun i => tabZ (mix (f i) (g i))) := by
  have pos := lt_of_lt_of_le (Fintype.card_pos (α := X)) hr
  haveI : NeZero r := ⟨pos.ne'⟩
  obtain ⟨scale,hscale,A,B,C,H⟩ := hc
  let t i := r^s i
  let tmp := fun i => (env i).pair ((tabZ (f i)).pair (tabZ (g i)))
  let v := fun i => tabZ (fun z => (scale : ℤ)^s i * mix (f i) (g i) z)
  have run : Can n tmp t v := by
    apply ((bilin_scaled_ok A B C scale _ H f g hs (Fast.comp (Can.fst ..) fs)
      (Fast.fst (Can.snd ..)) (Fast.snd (Can.snd ..))).le (s := t) ?_).congr
    · intro i
      refine congrArg tabZ (funext fun z => ?_)
      apply congrArg (_ * ·)
      apply Finset.sum_congr rfl
      intro x _
      have eq (y : Wrd X (s i)) : (∏ j, if x j + y j = z j then (1 : ℤ) else 0) =
          if y = z-x then 1 else 0 := by
        rw [Fintype.prod_ite_zero,Finset.prod_const_one]
        by_cases hy : ∀ j, x j + y j = z j <;>
          simp [funext_iff,eq_sub_iff_add_eq,add_comm (y _),hy]
      simp only [eq,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    · intro i
      simp only [bilinCost,t,Fintype.card_fin,max_le_iff]
      have le := Nat.pow_le_pow_left hr (s i)
      exact ⟨⟨le,le⟩,le,le_rfl⟩
  refine serial (keep (serial (keep (parallel cf cg)) run)) ((tabZ_ok _ hs
    (Fast.comp (Can.fst ..) fs) ?_).le fun i => Nat.pow_le_pow_left hr _)
  intro Y p e z back fz
  have sp := hs.comp p
  have fp := pullFast p back.fst fs
  have val : FastZ (n ∘ p) e (fun j => (scale : ℤ)^s (p j) * mix (f (p j)) (g (p j)) (z j)) :=
    tabZ_get sp fp (f := fun j x => (scale : ℤ)^s (p j) * mix (f (p j)) (g (p j)) x) back.snd fz
  let F := fun j => (scale : ℤ)^s (p j)
  have fF : FastZ (n ∘ p) e F := by
    simpa only [F,Nat.cast_pow,Function.comp_def] using (FastN.cast ((FastN.const scale).pow fp sp.slow))
  have pF : Poly (n ∘ p) (fun j => (F j).natAbs) := by
    simpa only [F,Int.natAbs_pow,Int.natAbs_natCast,Function.comp_def] using sp.pow scale
  have pQ : Poly (n ∘ p) (fun j => (mix (f (p j)) (g (p j)) (z j)).natAbs) :=
    ((sp.pow (card X)).mul ((pa.mul pb).comp p)).mono fun j => mix_bound _ _ _ _ _ (hf _) (hg _)
  apply (val.div fF (by simpa only [Int.natAbs_mul,F] using pF.mul pQ) pF).congr
  intro j; simp [F,hscale.ne']

end Boost.Paint
