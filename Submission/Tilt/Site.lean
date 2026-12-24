/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Tilt.Counts
import Submission.Tilt.Model

noncomputable section
open scoped Classical
open Finset
open Fintype (card)
namespace Boost.Turn.Tilt
open Mid (Bits)
open Mid.FrameBuild (bits_card)
open Wheel.Sites (Site)

abbrev Loc (n : ℕ) := Idx n × Pos
abbrev Shifts (n : ℕ) := Idx n → Pos
abbrev Draw (n : ℕ) := Idx n → Frame
abbrev Form (n : ℕ) := Counts n × Draw n
abbrev Word (n : ℕ) := Bits (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n) × Bits (630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n)

def Valid := ∀ (b : Fin 4) (u : Frame),
  (∑ p : Pos, if blue b u p then 1 else 0 : ℕ) = ![1,2,3,4] b

variable {n : ℕ}

abbrev mask (s : Form n) (x : Loc n) := blue (flag s.1 x.1) (s.2 x.1) x.2

variable (hc : Valid)

include hc in
theorem card_mask (s : Form n) : card {x // mask s x} = 630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n := by
  rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  change (∑ i, ∑ p : Pos, if blue (flag s.1 i) (s.2 i) p then 1 else 0 : ℕ) = _
  simp_rw [show ∀ b u, (∑ p : Pos, if blue b u p then 1 else 0 : ℕ) = ![1,2,3,4] b from hc]
  rw [split_sum s.1 ![1,2,3,4]]
  change (21885978650801738288812829241120580574186442663003176897265665256699544844063221534914744309653012*n) • (1:ℕ) + ((119653231986396559634095295536258855101751005953971268329004095645134279759931835512140587780331649*n) • (2:ℕ) + ((64913683553058803636915969920144662990135399861793365917281859474556670337517517986013443054479009*n) • (3:ℕ) + (43703482224401510809567177734742210887532645125461632071175632985082807429040830063032766896985816*n) • (4:ℕ))) = _
  simp only [smul_eq_mul]; omega

def addrY (s : Form n) : Bits (630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) ≃ ({x // mask s x} → ZMod 2) :=
  Fintype.equivOfCardEq (by rw [bits_card, Fintype.card_fun, ZMod.card, card_mask hc])

def addrZ (s : Form n) : Bits (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n) ≃ ({x // ¬ mask s x} → ZMod 2) :=
  Fintype.equivOfCardEq (by
    rw [bits_card, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, card_mask hc,
      Fintype.card_prod, Fintype.card_fin, show card Pos = 7 by decide]
    congr 1; omega)

def put (s : Form n) (w : Word n) (x : Loc n) : ZMod 2 :=
  if hx : mask s x then addrY hc s w.2 ⟨x,hx⟩ else addrZ hc s w.1 ⟨x,hx⟩

def get (s : Form n) (v : Loc n → ZMod 2) : Word n :=
  ((addrZ hc s).symm fun x => v x.val, (addrY hc s).symm fun x => v x.val)

theorem put_get (s : Form n) (v : Loc n → ZMod 2) (x : Loc n) : put hc s (get hc s v) x = v x := by
  simp [put,get]

def shift (a : Shifts n) (x : Loc n) : Loc n := (x.1, x.2 + a x.1)

def move (s t : Form n) (a : Shifts n) (w : Word n) :=
  get hc t fun x => put hc s w (shift a x)

def size (s t : Form n) (i : Idx n) (h : Pos) :=
  overlap (flag s.1 i) (flag t.1 i) (s.2 i) (t.2 i) h

theorem free_card (s t : Form n) (a : Shifts n) :
    card {x // mask t x ∧ mask s (shift a x)} = ∑ i, size s t i (a i) := by
  rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  simp only [size, overlap, card_filter, mask, shift]
  rfl

def price (s t : Form n) (a : Shifts n) : ℚ :=
  2^(1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n) * ∏ i, 2^size s t i (a i)

theorem bound (s t : Form n) (a : Shifts n) : ∃ u : Finset (Word n), (u.card : ℚ) ≤ price s t a ∧
    ∀ w, (w.1,(move hc s t a w).2) ∈ u := by
  let Free := {x // mask t x ∧ mask s (shift a x)}
  let dec (v : Bits (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n) × (Free → ZMod 2)) : Word n :=
    (v.1, (addrY hc t).symm fun x => if hx : mask s (shift a x.val) then
      v.2 ⟨x.val,x.property,hx⟩ else addrZ hc s v.1 ⟨_,hx⟩)
  refine ⟨univ.image dec, ?_, ?_⟩
  · apply (Nat.cast_le.mpr card_image_le).trans
    rw [card_univ, Fintype.card_prod, bits_card, Fintype.card_fun, ZMod.card,
      show card Free = _ from free_card s t a, price, ← Finset.prod_pow_eq_pow_sum]
    simp
  · intro w
    refine mem_image.mpr ⟨(w.1,fun x => put hc s w (shift a x.val)),mem_univ _, Prod.ext rfl ?_⟩
    dsimp [dec,move,get]
    congr 1
    funext x
    simp only [put]
    split_ifs <;> rfl

def site (n : ℕ) : Site where
  Z := Bits (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n)
  Y := Bits (630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n)
  F := Form n
  H := Shifts n
  seven a := by
    funext i
    rw [Pi.smul_apply, Pi.zero_apply]
    exact (show ∀ x : Pos, (7:ℕ) • x = 0 by decide +kernel) (a i)
  act := move hc
  comp s t u a b w := by
    simp only [move,put_get,shift,Pi.add_apply,add_assoc]
  zero s w := by
    have hz : (fun x : {x // ¬ mask s x} => put hc s w x.val) = addrZ hc s w.1 :=
      funext fun x => dif_neg x.property
    have hy : (fun x : {x // mask s x} => put hc s w x.val) = addrY hc s w.2 :=
      funext fun x => dif_pos x.property
    simp [move,get,shift,hz,hy]
  cost := price
  bound := bound hc

end Boost.Turn.Tilt
