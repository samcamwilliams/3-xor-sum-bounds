/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Tilt.Site

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Pocket.Placement
open Mid (Bits)
open Turn.Tilt

abbrev X (n : ℕ) := Bits (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n)
abbrev Y (n : ℕ) := Bits (630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n)

variable {n : ℕ} (hc : Valid) (s t : Form n) (a : Shifts n)

private theorem reverse_shift (x : Loc n) : shift (-a) (shift a x) = x := by
  simp [shift]

def blend (y : Y n) (v : {x // mask s x} → ZMod 2) : Y n :=
  (addrY hc s).symm fun x =>
    if mask t (shift (-a) x.val) then v x else addrY hc s y x

def trim (y : Y n) : Y n := blend hc s t a y 0

theorem recover (z : X n) (y v : Y n)
    (hm : trim hc s t a y = trim hc s t a v)
    (hv : (move hc s t a (z,y)).2 = (move hc s t a (z,v)).2) : y = v := by
  apply (addrY hc s).injective
  funext x
  by_cases hx : mask t (shift (-a) x.val)
  · have he := congrFun (congrArg (addrY hc t) hv) ⟨_,hx⟩
    have hs : shift a (shift (-a) x.val) = x.val := by simp [shift]
    simp only [move, Turn.Tilt.get, Equiv.apply_symm_apply, hs, put, dif_pos x.property] at he
    exact he
  · have he := congrFun (congrArg (addrY hc s) hm) x
    simpa only [trim, blend, Equiv.apply_symm_apply, if_neg hx] using he

theorem glue (z : X n) (y v : Y n) :
    ∃ u, trim hc s t a u = trim hc s t a y ∧
      (move hc s t a (z,u)).2 = (move hc s t a (z,v)).2 := by
  refine ⟨blend hc s t a y (addrY hc s v), ?_, ?_⟩
  · unfold trim blend
    rw [Equiv.apply_symm_apply]
    congr 1
    funext x
    split_ifs <;> rfl
  · simp only [move, Turn.Tilt.get]
    congr 1
    funext x
    unfold put
    split_ifs <;> simp only [blend, Equiv.apply_symm_apply, reverse_shift, if_pos x.property]

include hc in
private theorem order_card : card (Fin (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n)) = card {x // ¬ mask s x} := by
  rw [Fintype.card_subtype_compl, card_mask hc, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, show card Pos = 7 by decide]
  omega

def order : Fin (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n) ≃ {x // ¬ mask s x} :=
  Fintype.equivOfCardEq (order_card hc s)

def arrange (z : X n) : X n := fun k => addrZ hc s z (order hc s k)

theorem arrange_surj : Function.Surjective (arrange hc s) := by
  intro x
  refine ⟨(addrZ hc s).symm fun j => x ((order hc s).symm j), ?_⟩
  funext k
  simp [arrange]

def fromY (y : Y n) : X n := fun k =>
  let x := shift a (order hc t k).val
  if hx : mask s x then addrY hc s y ⟨x,hx⟩ else 0

def fromZ (z : X n) : X n := fun k =>
  let x := shift a (order hc t k).val
  if hx : mask s x then 0 else addrZ hc s z ⟨x,hx⟩

theorem partition (z : X n) (y : Y n) (k : Fin (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n)) :
    let x := arrange hc t (move hc s t a (z,y)).1
    let l := fromY hc s t a (trim hc s t a y)
    let r := fromZ hc s t a z
    (x k = l k ∧ r k = 0) ∨ (x k = r k ∧ l k = 0) := by
  simp only [arrange, move, Turn.Tilt.get, Equiv.apply_symm_apply, put, fromY, fromZ]
  split_ifs
  · left
    simp only [trim, blend, Equiv.apply_symm_apply, reverse_shift, if_neg (order hc t k).property,
      and_self]
  · exact Or.inr ⟨rfl,rfl⟩

end Boost.Pocket.Placement
