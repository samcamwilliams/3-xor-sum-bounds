/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Cones

namespace Boost.Chord.Mirror

def Strip (h : Rates) (eps : ℕ) (o c : Cell) :=
  ∀ x y : ℝ, c.holds x y → o.holds x y ∨ localize h x y eps

theorem stripLeaf {h : Rates} {eps : ℕ} {c : Cell} (t : Ticket) (ok : approve h eps c t = true)
    (o : Cell) : Strip h eps o c := fun x y hc => .inr (leaf t ok x y hc)

theorem stripSkip {h : Rates} {eps : ℕ} {o : Cell} : Strip h eps o o :=
  fun _ _ hc => .inl hc

theorem stripX {h : Rates} {eps : ℕ} {l r u v : ℕ} {o : Cell} (middle : ℕ)
    (left : Strip h eps o ⟨l,middle,u,v⟩) (right : Strip h eps o ⟨middle,r,u,v⟩) :
    Strip h eps o ⟨l,r,u,v⟩ := by
  intro x y hx
  cases le_total x (coord middle) with
  | inl hl => exact left x y ⟨hx.1,hl,hx.2.2⟩
  | inr hr => exact right x y ⟨hr,hx.2⟩

theorem stripY {h : Rates} {eps : ℕ} {l r u v : ℕ} {o : Cell} (middle : ℕ)
    (left : Strip h eps o ⟨l,r,u,middle⟩) (right : Strip h eps o ⟨l,r,middle,v⟩) :
    Strip h eps o ⟨l,r,u,v⟩ := by
  intro x y hx
  cases le_total y (coord middle) with
  | inl hl => exact left x y ⟨hx.1,hx.2.1,hx.2.2.1,hl⟩
  | inr hr => exact right x y ⟨hx.1,hx.2.1,hr,hx.2.2.2⟩

def Paid (h : Rates) (c : Cell) :=
  ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → c.holds (x/z) (y/z) →
    (∃ eps : ℝ, 0 ≤ poly h eps x y z ∧ (eps = 0 ∨ localize h (x/z) (y/z) eps)) ∨ near h (x/z) (y/z)

theorem start {h : Rates} {c : Cell} {eps : ℕ} {o : Ray}
    (hm : Whole h eps o) (hl : Covered h eps c) : Paid h c := by
  intro x y z hx hy hz hin
  exact .inl ⟨_,hm x y z hx hy hz,.inr (hl _ _ hin)⟩

theorem extend {h : Rates} {c d : Cell} {eps : ℕ}
    (prev : Paid h c) (hm : Beyond h eps c) (hl : Strip h eps c d) : Paid h d := by
  intro x y z hx hy hz hin
  rcases hm x y z hx hy hz with h | h
  · exact prev _ _ _ hx hy hz h
  rcases hl _ _ hin with h' | h'
  · exact prev _ _ _ hx hy hz h'
  exact .inl ⟨_,h,.inr h'⟩

theorem conclude {h : Rates} {c : Cell} (prev : Paid h c) (hm : Beyond h 0 c) : Coupon h := by
  intro x y z hx hy hz
  rcases hm x y z hx hy hz with h | h
  · exact prev _ _ _ hx hy hz h
  exact .inl ⟨_,h,.inl (by simp)⟩

end Boost.Chord.Mirror
