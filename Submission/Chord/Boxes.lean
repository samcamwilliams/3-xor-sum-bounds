/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Boost.Chord

def scale : ℤ := 10^126

structure Box where
  l : ℤ
  r : ℤ
  ok : Bool := true
  deriving Repr

def Box.mem (a : Box) (x : ℝ) := a.ok = true → (a.l:ℝ) ≤ x * scale ∧ x * scale ≤ a.r
def point (n : ℕ) : Box := ⟨n*scale,n*scale,true⟩
instance (n : ℕ) : OfNat Box n := ⟨point n⟩
instance : Add Box := ⟨fun a b => ⟨a.l+b.l,a.r+b.r,a.ok && b.ok⟩⟩
instance : Sub Box := ⟨fun a b => ⟨a.l-b.r,a.r-b.l,a.ok && b.ok⟩⟩
instance : Mul Box := ⟨fun a b =>
  let ll := a.l*b.l
  let lr := a.l*b.r
  let rl := a.r*b.l
  let rr := a.r*b.r
  ⟨min (min ll lr) (min rl rr) / scale,-(-max (max ll lr) (max rl rr) / scale),a.ok && b.ok⟩⟩
instance : Div Box := ⟨fun a b =>
  ⟨min (a.l*scale/b.l) (a.l*scale/b.r),max (a.r*scale/b.l) (a.r*scale/b.r)+1,
    a.ok && b.ok && decide (0 < b.l)⟩⟩
instance : Min Box := ⟨fun a b => ⟨min a.l b.l,min a.r b.r,a.ok && b.ok⟩⟩
instance : Max Box := ⟨fun a b => ⟨max a.l b.l,max a.r b.r,a.ok && b.ok⟩⟩
def hull (a b : Box) : Box := ⟨min a.l b.l,max a.r b.r,a.ok && b.ok⟩
def Box.pos (a : Box) : Bool := a.ok && decide (0 < a.l)
def Box.nn (a : Box) : Bool := a.ok && decide (0 ≤ a.l)

def BoxSound : Prop := (∀ n : ℕ, (point n).mem n) ∧
  (∀ {a b : Box} {x y : ℝ}, a.mem x → b.mem y → (a+b).mem (x+y)) ∧
  (∀ {a b : Box} {x y : ℝ}, a.mem x → b.mem y → (a-b).mem (x-y)) ∧
  (∀ {a b : Box} {x y : ℝ}, a.mem x → b.mem y → (a*b).mem (x*y)) ∧
  (∀ {a b : Box} {x y : ℝ}, a.mem x → b.mem y → (a/b).mem (x/y)) ∧
  (∀ {a b : Box} {x y : ℝ}, a.mem x → b.mem y → (min a b).mem (min x y)) ∧
  (∀ {a b : Box} {x y : ℝ}, a.mem x → b.mem y → (max a b).mem (max x y)) ∧
  (∀ {a b : Box} {x y z : ℝ}, a.mem x → b.mem y → x ≤ z → z ≤ y → (hull a b).mem z) ∧
  (∀ {a : Box} {x : ℝ}, a.mem x → a.pos = true → 0 < x) ∧
  (∀ {a : Box} {x : ℝ}, a.mem x → a.nn = true → 0 ≤ x)

end Boost.Chord
