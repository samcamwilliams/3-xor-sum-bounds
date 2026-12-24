/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Cell

namespace Boost.Chord.Mirror

def Covered (h : Rates) (eps : ℕ) (c : Cell) := ∀ x y : ℝ, c.holds x y → localize h x y eps

theorem leaf {h : Rates} {eps : ℕ} {c : Cell} (t : Ticket) (ok : approve h eps c t = true) :
    Covered h eps c := fun _ _ => approve_ok t ok

theorem splitX {h : Rates} {eps : ℕ} {l r u v : ℕ} (middle : ℕ)
    (left : Covered h eps ⟨l,middle,u,v⟩) (right : Covered h eps ⟨middle,r,u,v⟩) :
    Covered h eps ⟨l,r,u,v⟩ := by
  intro x y hx
  cases le_total x (coord middle) with
  | inl hl => exact left x y ⟨hx.1,hl,hx.2.2⟩
  | inr hr => exact right x y ⟨hr,hx.2⟩

theorem splitY {h : Rates} {eps : ℕ} {l r u v : ℕ} (middle : ℕ)
    (left : Covered h eps ⟨l,r,u,middle⟩) (right : Covered h eps ⟨l,r,middle,v⟩) :
    Covered h eps ⟨l,r,u,v⟩ := by
  intro x y hx
  cases le_total y (coord middle) with
  | inl hl => exact left x y ⟨hx.1,hx.2.1,hx.2.2.1,hl⟩
  | inr hr => exact right x y ⟨hx.1,hx.2.1,hr,hx.2.2.2⟩

structure Ray where
  x : ℕ
  y : ℕ
  z : ℕ

def shift (o a : Ray) (n : ℕ) : Ray := ⟨o.x+n*a.x,o.y+n*a.y,o.z+n*a.z⟩

def cone (h : Rates) (eps : ℕ) (o a b : Ray) :=
  ∀ s t u : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤ u →
    0 ≤ poly h eps (o.x*s+a.x*t+b.x*u) (o.y*s+a.y*t+b.y*u) (o.z*s+a.z*t+b.z*u)

def enclosed (c : Cell) (o : Ray) :=
  c.L * o.z ≤ 100000000*o.x ∧ 100000000*o.x ≤ c.R * o.z ∧
  c.U * o.z ≤ 100000000*o.y ∧ 100000000*o.y ≤ c.V * o.z

instance (c : Cell) (o : Ray) : Decidable (enclosed c o) := by unfold enclosed; infer_instance

def BandOK (h : Rates) (eps : ℕ) (c : Cell) (o a b : Ray) :=
  ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ enclosed c o ∧ enclosed c (shift o a r) ∧ enclosed c (shift o b s) ∧
    cone h eps (shift o a r) (shift o b s) a ∧ cone h eps (shift o b s) a b

def Whole (h : Rates) (eps : ℕ) (o : Ray) :=
  ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → 0 ≤ poly h eps x y z

def Beyond (h : Rates) (eps : ℕ) (c : Cell) :=
  ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → c.holds (x/z) (y/z) ∨ 0 ≤ poly h eps x y z

def sector (f : Ray → Ray → Prop) :=
  f ⟨1,0,0⟩ ⟨1,0,1⟩ ∧ f ⟨1,0,1⟩ ⟨0,0,1⟩ ∧ f ⟨0,0,1⟩ ⟨0,1,2⟩ ∧
  f ⟨0,1,2⟩ ⟨0,1,0⟩ ∧ f ⟨0,1,0⟩ ⟨2,1,0⟩ ∧ f ⟨2,1,0⟩ ⟨1,0,0⟩

def Cones : Prop := ∀ {h : Rates} {eps : ℕ} {o : Ray}, 0 < o.x → 0 < o.y → 0 < o.z →
  (sector (cone h eps o) → Whole h eps o) ∧
  ∀ {c : Cell}, sector (BandOK h eps c o) → Beyond h eps c

end Boost.Chord.Mirror
