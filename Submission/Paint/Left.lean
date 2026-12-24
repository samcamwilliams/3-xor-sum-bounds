/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Paint.Filter

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Paint
open Joint Offset Tensor Shell Turn Pocket Strip RowsOf
open Mid (Bits)

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

variable {G E U C I : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C]
  [Fintype G] [Fintype E] [Fintype U] [Fintype C]
  {f d h t o J b : ℕ} {L : Flag h J} (B : Board G (E × U) f d h t o)

namespace LeftBuild

def alphabet (a : Septs h) := B.dual a ×ˢ (Finset.univ : Finset (G × E))

def shift (a : Septs h) (w : RowsOf.Left G E t f) := B.sep.unit a w.1.1 w.1.2

def fill (w : RowsOf.Left G E t f) (u : U) : RowsOf.Left G (E × U) t f :=
  (w.1,w.2.1,w.2.2,u)

variable {k : ℕ} (D : Jobs G E (U × C) k) (T : Tint G E U k)

def color (x : RowsOf.Side L b k (alphabet B)) :=
  red D T (fun j => (shift B (x.1.val j) (x.2.val j)).1 + (x.2.val j).2.1)
    (fun j => (shift B (x.1.val j) (x.2.val j)).2.1 + (x.2.val j).2.2)

def expand (x : RowsOf.Side L b k (alphabet B)) : {y : Y B L b k // activeL B D T y} :=
  ⟨⟨x.1,fun j => fill (x.2.val j) (color B D T x j - (shift B (x.1.val j) (x.2.val j)).2.2),
    fun j => Finset.mem_product.mpr ⟨(Finset.mem_product.mp (x.2.property j)).1,Finset.mem_univ _⟩⟩,
    by
      funext j
      change (shift B (x.1.val j) (x.2.val j)).2.2 +
        (color B D T x j - (shift B (x.1.val j) (x.2.val j)).2.2) = color B D T x j
      exact add_sub_cancel ..⟩

def shrink (y : Y B L b k) : RowsOf.Side L b k (alphabet B) :=
  ⟨y.1,fun j => ((y.2.val j).1,(y.2.val j).2.1,(y.2.val j).2.2.1),
    fun j => Finset.mem_product.mpr ⟨(Finset.mem_product.mp (y.2.property j)).1,Finset.mem_univ _⟩⟩

def equiv : RowsOf.Side L b k (alphabet B) ≃ {y : Y B L b k // activeL B D T y} where
  toFun := expand B D T
  invFun := fun y => shrink B y.val
  left_inv := fun _ => rfl
  right_inv := by
    intro y
    apply Subtype.ext
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    funext j
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    have eq := congrFun y.property j
    exact sub_eq_iff_eq_add'.mpr eq.symm

end LeftBuild

open LeftBuild

variable {n s cost : I → ℕ} {env : I → Val} {D : ∀ i, Jobs G E (U × C) (s i)}
  {T : ∀ i, Tint G E U (s i)}

theorem list_left (hs : Short n s) (fs : FastN n env s) (hd : JobsOK n env D)
    (ht : TintOK n s env T) (hw : WeightsOK L b n s env) (hh : ∀ i, (7^h)^s i ≤ cost i)
    (hl : ∀ i, (∑ x : Off L b (s i), ∏ j, (B.dual (x.val j)).card) * (card G * card E)^s i ≤ cost i) :
    Listed n env cost (fun i => {y : RowsOf.Y B L b (s i) // activeL B (D i) (T i) y})
      (fun _ y => RowsOf.vals y.val) := by
  have hy := RowsOf.side hs fs hw (alphabet B) hh (fun i => by
    simpa only [alphabet,Finset.card_product,Finset.card_univ,Fintype.card_prod,
      Finset.prod_mul_distrib,Finset.prod_const,Fintype.card_fin,Finset.sum_mul,mul_pow] using hl i)
  refine hy.map (fun i => LeftBuild.equiv B (D i) (T i)) ?_
  let p := (Sigma.fst : (Σ i, RowsOf.Side L b (s i) (alphabet B)) → I)
  let e := withRow env (X := fun i => RowsOf.Side L b (s i) (alphabet B)) (fun _ => vals)
  have back : Fast (n ∘ p) e (env ∘ p) := Can.fst ..
  have sp := hs.comp p
  have fp : FastN (n ∘ p) e (s ∘ p) := pullFast p back fs
  have fa : FastV (n ∘ p) e (s := s ∘ p) (fun z => z.2.1.val) := Fast.fst (Can.snd ..)
  have fw : FastV (n ∘ p) e (s := s ∘ p) (fun z => z.2.2.val) := Fast.snd (Can.snd ..)
  have fu := FastV.zip sp fp fa fw (shift B)
  have fx := FastV.zip sp fp fu fw (fun u w => u.1 + w.2.1)
  have fe := FastV.zip sp fp fu fw (fun u w => u.2.1 + w.2.2)
  have job : JobOK n env (fun i => D i 0) := hd.ok id (fun _ => 0) Can.id
    (FastV.const hs fs (0 : E))
  have ff := FastV.map sp fp (job.f p _ _ back fx fe) Prod.fst
  have fl := ht.lin p _ back (FastV.zip sp fp fx fe Prod.mk)
  have fc := FastV.sub sp fp (FastV.add sp fp ff fl) (FastV.map sp fp fu fun u => u.2.2)
  exact Fast.pair fa (FastV.zip sp fp fw fc fill)

#print axioms list_left

end Boost.Paint
