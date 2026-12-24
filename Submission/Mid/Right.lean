/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Mid.Defs
import Submission.Offset.ShiftDiff

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Mid
open Offset Joint Tensor

variable {G E C I : Type} [Fintype G] [Fintype E] [Fintype C] [AddCommGroup G]
  [AddCommGroup E] [AddCommGroup C] {s m n : I → ℕ} {e : I → Val}

def rhs {d : ℕ} (D : Jobs G E C d) (z y : Wrd G d) (u t : Wrd E d) :=
  (D 0).g y (u-t) - (D t).tag z

def rightCount {d : ℕ} (D : Jobs G E C d) (z y : Wrd G d) (u : Wrd E d) (v : Wrd C d) (k : ℕ) :=
  ∑ t : Wrd E d, if ∀ q, q.val < k → rhs D z y u t q = v q then 1 else 0

abbrev Found {d : ℕ} (D : Jobs G E C d) (z y : Wrd G d) (u : Wrd E d) (v : Wrd C d) :=
  {t : Wrd E d // rhs D z y u t = v}

structure RightOK (n : I → ℕ) (e : I → Val) {s : I → ℕ} (D : ∀ i, Jobs G E C (s i))
    (z y : ∀ i, Wrd G (s i)) : Prop where
  count : ∀ (u : ∀ i, Wrd E (s i)) (v : ∀ i, Wrd C (s i)) (k : I → ℕ),
    FastV n e u → FastV n e v → FastN n e k → (∀ i, k i ≤ s i) →
      FastN n e (fun i => rightCount (D i) (z i) (y i) (u i) (v i) (k i))
  found : ∀ (u : ∀ i, Wrd E (s i)) (v : ∀ i, Wrd C (s i)),
    FastV n e u → FastV n e v →
      Listed n e (fun i => card (Found (D i) (z i) (y i) (u i) (v i)))
        (fun i => Found (D i) (z i) (y i) (u i) (v i)) (fun _ t => vec t.val)

def Hot (n : I → ℕ) (e : I → Val) {m s : I → ℕ} (D : ∀ i, Jobs G E C (s i))
    (F : ∀ i, Slot G (m i) (s i)) : Prop :=
  ∀ {J : Type} (p : J → I) {env : J → Val} (i j : ∀ z, Fin (m (p z))),
    Fast (n ∘ p) env (e ∘ p) → FastN (n ∘ p) env (fun z => (i z).val) →
    FastN (n ∘ p) env (fun z => (j z).val) → (∀ z, i z ≠ j z) →
    RightOK (n ∘ p) env (fun z => D (p z)) (fun z => (F (p z)).x + (F (p z)).y (i z))
      (fun z => (F (p z)).y (j z))

theorem SlotOK.pull {F : ∀ i, Slot G (m i) (s i)} (h : SlotOK n e F)
    {J : Type} (p : J → I) {env : J → Val} (hr : Fast (n ∘ p) env (e ∘ p)) :
    SlotOK (n ∘ p) env (fun j => F (p j)) := ⟨pullFast p hr h.x,h.y.pull p hr⟩

theorem Hot.pull {D : ∀ i, Jobs G E C (s i)} {F : ∀ i, Slot G (m i) (s i)} (h : Hot n e D F)
    {J : Type} (p : J → I) {env : J → Val} (hr : Fast (n ∘ p) env (e ∘ p)) :
    Hot (n ∘ p) env (fun j => D (p j)) (fun j => F (p j)) :=
  fun {_} u {_} i j hu => h (p ∘ u) i j (pullFast u hu hr)

def ColdGoal : Prop := ∀ {G E C I : Type} [Fintype G] [Fintype E] [Fintype C]
    [AddCommGroup G] [AddCommGroup E] [AddCommGroup C] {n m s : I → ℕ} {e : I → Val}
    (D : ∀ i, Jobs G E C (s i)) (F : ∀ i, Slot G (m i) (s i)),
    Short n s → FastN n e s → Poly n m → FastN n e m →
    JobsOK n e D → SlotOK n e F → Hot n e D F → card E ≤ card C →
    ∃ (d : I → Val) (δ : ∀ i, Fin (m i) → Wrd C (s i)),
      Can n e (fun i => m i ^ 2 * card E ^ s i) d ∧ Fast n d e ∧
      ListOK n d (fun i j => vec (δ i j)) ∧ Access n d (fun i => corr (D i) (F i) (δ i))

end Boost.Mid
