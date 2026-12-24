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
  {f d h t o J b m : ℕ} {L : Flag h J}
  (B : Board G (E × U) f d h t o) [Roster B] (K : G × E × U → RBits f d)

def okKey (D : Jobs G E (U × C) m) (T : Tint G E U m) (z : Keys B L b m) :=
  selected D T B K z.2.val ∧ sieved B z

private def completeRight (D : Jobs G E (U × C) m) (T : Tint G E U m) :
    (Σ _ : {z : Keys B L b m // okKey B K D T z}, Wrd E m) ≃
      {z : Z B L b m // activeR B K D T z} where
  toFun x :=
    let z := x.1.val
    let y := fun j => B.see (z.1.val j) (z.2.val j)
    ⟨⟨z.1,join z.2.val (join x.2 (blue D T y x.2)),fun j =>
      Finset.mem_product.mpr ⟨z.2.property j,Finset.mem_univ _⟩⟩,x.1.property,rfl⟩
  invFun z :=
    ⟨⟨⟨z.val.1,fst z.val.2.val,fun j => (Finset.mem_product.mp (z.val.2.property j)).1⟩,
      z.property.1⟩,fst (snd z.val.2.val)⟩
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    funext j
    exact Prod.ext rfl (Prod.ext rfl (congrFun z.property.2.symm j))

variable {n s cost : I → ℕ} {env : I → Val}
  {D : ∀ i, Jobs G E (U × C) (s i)} {T : ∀ i, Tint G E U (s i)}

omit [AddCommGroup C] in
theorem list_right (hs : Short n s) (fs : FastN n env s) (hd : JobsOK n env D)
    (ht : TintOK n s env T)
    (hy : Listed n env cost (fun i => Keys B L b (s i)) (fun _ x => RowsOf.vals x))
    (hz : ∀ i, card {z : Keys B L b (s i) // okKey B K (D i) (T i) z} * (card E)^s i ≤ cost i) :
    Listed n env cost (fun i => {z : Z B L b (s i) // activeR B K (D i) (T i) z})
      (fun _ z => RowsOf.vals z.val) := by
  let X i := {z : Keys B L b (s i) // okKey B K (D i) (T i) z}
  have keys : Listed n env cost X (fun _ z => RowsOf.vals z.val) := by
    apply hy.filter (fun i => okKey B K (D i) (T i))
    let u := (Sigma.fst : (Σ i, Keys B L b (s i)) → I)
    let e := withRow env (X := fun i => Keys B L b (s i)) (fun _ => RowsOf.vals)
    have back : Fast (n ∘ u) e (env ∘ u) := Can.fst ..
    have fw : FastV (n ∘ u) e (s := s ∘ u) (fun z => z.2.2.val) := Fast.snd (Can.snd ..)
    have ss := hs.comp u
    have fp := pullFast u back fs
    have fr : FastP (n ∘ u) e (fun z => ∀ j, okRow B K (z.2.2.val j).1) := by
      apply (FastV.eq ss fp (FastV.map ss fp fw Prod.fst)
        (FastV.map ss fp fw (fun w => K (B.R w.1)))).congr
      intro i; simp only [funext_iff,okRow,Function.comp_apply,u]; congr 2
    have fx := FastV.map ss fp fw (fun w => (B.R w.1).1)
    have fa := FastV.map ss fp fw (fun w => (B.R w.1).2.1)
    have job := hd.ok u _ back fa
    have tag := job.tag id _ Can.id fx
    have fl := ht.lin u _ back (FastV.zip ss fp fx fa Prod.mk)
    have fb : FastV (n ∘ u) e (s := s ∘ u) (fun z => (T (u z)).bias) := pullFast u back ht.bias
    exact (fr.and (FastV.eq ss fp (FastV.map ss fp fw (fun w => (B.R w.1).2.2))
      (FastV.add ss fp (FastV.map ss fp tag Prod.fst) (FastV.add ss fp fl fb)))).and
        (sieved_fast B hs fs)
  have words := (Listed.words E hs fs).pull (Sigma.fst : (Σ i, X i) → I)
    (d := withRow env (X := X) (fun _ z => RowsOf.vals z.val)) (Can.fst ..)
  refine Listed.mono ((keys.bind words).map (fun i => completeRight B K (D i) (T i)) ?_) ?_
  · let Y i := Σ _ : X i, Wrd E (s i)
    let u := (Sigma.fst : (Σ i, Y i) → I)
    let e := withRow env (X := Y) (fun _ x => .pair (RowsOf.vals x.1.val) (vec x.2))
    have back : Fast (n ∘ u) e (env ∘ u) := Can.fst ..
    have fm : FastV (n ∘ u) e (s := s ∘ u) (fun z => z.2.1.val.1.val) :=
      Fast.fst (Fast.fst (Can.snd ..))
    have fw : FastV (n ∘ u) e (s := s ∘ u) (fun z => z.2.1.val.2.val) :=
      Fast.snd (Fast.fst (Can.snd ..))
    have fa : FastV (n ∘ u) e (s := s ∘ u) (fun z => z.2.2) := Fast.snd (Can.snd ..)
    have ss := hs.comp u
    have fp := pullFast u back fs
    have fy := FastV.zip ss fp fm fw B.see
    have job := hd.ok u (fun _ => 0) back (FastV.const ss fp (0 : E))
    have fg : FastV (n ∘ u) e (s := s ∘ u) (fun z => (D (u z) 0).g
        (fun j => B.see (z.2.1.val.1.val j) (z.2.1.val.2.val j)) z.2.2) :=
      job.g id _ _ Can.id fy fa
    have fl := ht.lin u _ back (FastV.zip ss fp fy (FastV.map ss fp fa Neg.neg) Prod.mk)
    have fb : FastV (n ∘ u) e (s := s ∘ u) (fun z => (T (u z)).bias) := pullFast u back ht.bias
    have fu := FastV.map ss fp (FastV.add ss fp (FastV.map ss fp fg Prod.fst)
      (FastV.add ss fp fl fb)) Neg.neg
    exact Fast.pair fm (FastV.zip ss fp fw (FastV.zip ss fp fa fu Prod.mk) Prod.mk)
  · refine Within.add (Within.of_le fun _ => le_rfl) (Within.of_le ?_)
    intro i
    simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Function.comp_apply] using hz i

end Boost.Paint
