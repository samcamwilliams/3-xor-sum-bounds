/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Plans

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell.Graph
open Joint Offset Tensor

variable {G E C : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup C]
  {f d h t o J s : ℕ}

abbrev Input (G E C : Type) (s : ℕ) := Wrd (Port G E C) s

def g (x : Input G E C s) : Wrd G s := fun j => (x j).1.1
def e (x : Input G E C s) : Wrd E s := fun j => (x j).1.2
def c (x : Input G E C s) : Wrd C s := fun j => (x j).2

def make (a : Wrd G s) (v : Wrd E s) (z : Wrd C s) : Input G E C s :=
  fun j => ((a j,v j),z j)

def point (x y : Input G E C s) := trip (g x) (g y) (e x - e y)

variable (B : Board G E f d h t o) (D : Jobs G E C s) (S : Trip G E s →+ Wrd C s)
  (L : Flag h J) (a : Wrd (Fin (J+1)) s)

def ink (left : Bool) (u : Wrd G s) (v : Wrd E s) :=
  if left then (D 0).f u v + S (trip u 0 v) else (D 0).g u v + S (trip 0 u (-v))

def val (left : Bool) (x : Input G E C s) : ℤ :=
  if c x = ink D S left (g x) (e x) then
    (if left then (D 0).wf else (D 0).wg) (g x) (e x) else 0

def embed (z : Trip G E s × Wrd E s) : Input G E C s × Input G E C s :=
  let u := z.1
  let v := τAt u + z.2
  (make (xAt u) v (ink D S true (xAt u) v),make (yAt u) z.2 (ink D S false (yAt u) z.2))

@[simp] theorem point_embed (z : Trip G E s × Wrd E s) :
    point (embed D S z).1 (embed D S z).2 = z.1 := by
  change trip (xAt z.1) (yAt z.1) (τAt z.1 + z.2 - z.2) = _
  rw [add_sub_cancel_right]
  rfl

def cell (u : Trip G E s) (x y : Input G E C s) : ℤ :=
  if (∀ j, B.atSlot L (a j) (point x y j) = B.atSlot L (a j) (u j)) ∧
      c x + c y = target D S u then 1 else 0

theorem off_graph (x y : Input G E C s) (hne : (x,y) ∉ Set.range (embed D S)) :
    val D S true x * val D S false y = 0 := by
  unfold val
  by_cases hl : c x = ink D S true (g x) (e x)
  · by_cases hr : c y = ink D S false (g y) (e y)
    · exfalso
      apply hne
      refine ⟨(point x y,e y),?_⟩
      change (make (g x) (e x - e y + e y) (ink D S true (g x) (e x - e y + e y)),
        make (g y) (e y) (ink D S false (g y) (e y))) = _
      rw [sub_add_cancel,←hl,←hr]
      rfl
    · rw [if_neg hr,mul_zero]
  · rw [if_neg hl,zero_mul]

theorem on_graph (u v : Trip G E s) (w : Wrd E s) :
    let x := (embed D S (v,w)).1
    let y := (embed D S (v,w)).2
    cell B D S L a u x y * (val D S true x * val D S false y) =
      if ∀ j, B.atSlot L (a j) (v j) = B.atSlot L (a j) (u j) then term D S u v w else 0 := by
  have h1 : trip (xAt v) 0 (τAt v + w) + trip 0 (yAt v) (-w) = v := by
    funext j
    simp [trip,xAt,τAt,yAt,Prod.mk_add_mk]
  have h2 : c (embed D S (v,w)).1 + c (embed D S (v,w)).2 =
      (D 0).f (xAt v) (τAt v+w) + (D 0).g (yAt v) w + S v := by
    change ink D S true (xAt v) (τAt v+w) + ink D S false (yAt v) w = _
    simp only [ink,if_true,Bool.false_eq_true,if_false]
    rw [add_add_add_comm,← map_add,h1]
  have h3 : val D S true (embed D S (v,w)).1 * val D S false (embed D S (v,w)).2 = weight D v w := by
    have hl : c (embed D S (v,w)).1 = ink D S true (g (embed D S (v,w)).1)
        (e (embed D S (v,w)).1) := rfl
    have hr : c (embed D S (v,w)).2 = ink D S false (g (embed D S (v,w)).2)
        (e (embed D S (v,w)).2) := rfl
    simp only [val,hl,hr,if_true,Bool.false_eq_true,if_false]
    rfl
  dsimp only
  rw [h3,cell,h2,point_embed]
  simp only [ite_and,ite_mul,one_mul,zero_mul,term,equal]
  split_ifs <;> simp_all only [if_pos,if_false]

variable [Fintype G] [Fintype E] [Fintype C]

theorem contraction (u : Trip G E s) :
    (∑ x, ∑ y, cell B D S L a u x y * (val D S true x * val D S false y)) =
      box B D S L a u := by
  rw [← Fintype.sum_prod_type']
  unfold box
  trans ∑ v, ∑ w, if ∀ j, B.atSlot L (a j) (v j) = B.atSlot L (a j) (u j) then term D S u v w else 0
  swap
  · simp only [Finset.sum_ite_irrel,Finset.sum_const_zero]
  symm
  rw [← Fintype.sum_prod_type']
  have inv : Function.LeftInverse (fun z => (point z.1 z.2, e z.2)) (embed D S) := by
    intro z
    exact Prod.ext (point_embed D S z) rfl
  apply Fintype.sum_of_injective (embed D S) inv.injective
  · rintro ⟨x,y⟩ hn
    simp only [off_graph D S x y hn,mul_zero]
  · rintro ⟨v,w⟩
    exact (on_graph B D S L a u v w).symm

end Boost.Shell.Graph
