/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.AuctionProof
import Submission.Joint.ListMore
import Submission.Offset.Rank

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Mid
open Joint Offset

abbrev Bits (a : ℕ) := Fin a → ZMod 2
def massBit {a : ℕ} (x : Bits a) : ℕ := ∏ t, if x t = 0 then 2 else 1
def massWord {a s : ℕ} (x : Wrd (Bits a) s) := ∏ t, massBit (x t)

variable {G E C I : Type} [Fintype G] [Fintype E] [Fintype C]
  [AddCommGroup G] [AddCommGroup E] [AddCommGroup C] {s m : ℕ}

def LinearGoal : Prop := ∀ (a b : ℕ) {I : Type} {n s : I → ℕ} {e : I → Val},
    Short n s → FastN n e s →
    ∃ (d : I → Val) (f : ∀ i, Wrd (Bits a) (s i) → Wrd (Bits b) (s i)),
      Can n e (fun i => (2^(a+b))^(2*s i)) d ∧
      (∀ i u v, f i (u+v) = f i u + f i v) ∧
      (∀ i, (2^b)^(s i) * (∑ u : Wrd (Bits a) (s i), if u = 0 then 0 else
        massWord u * massWord (f i u)) ≤ (3^(a+b))^(s i)) ∧
      ∀ {J : Type} (p : J → I) {env : J → Val} (u : ∀ j, Wrd (Bits a) (s (p j))),
        Fast (n ∘ p) env (d ∘ p) → FastV (n ∘ p) env u → FastV (n ∘ p) env (fun j => f (p j) (u j))

structure Slot (G : Type) (m s : ℕ) where
  x : Wrd G s
  y : Fin m → Wrd G s

structure SlotOK (n : I → ℕ) (e : I → Val) {m s : I → ℕ} (F : ∀ i, Slot G (m i) (s i)) : Prop where
  x : FastV n e (fun i => (F i).x)
  y : ListOK n e (fun i j => vec ((F i).y j))

structure Frame (G : Type) (a m s : ℕ) where
  slots : Fin a → Slot G m s

def cross {a : ℕ} (F : Frame G a m s) (z y : Wrd G s) :=
  ∃ (u : Fin a) (i j : Fin m), i ≠ j ∧ (F.slots u).x + (F.slots u).y i = z ∧ (F.slots u).y j = y

def crosses {a : ℕ} (F : Frame G a m s) : ℕ :=
  ∑ z : Wrd G s, ∑ y : Wrd G s, if cross F z y then 1 else 0

def covers {a : ℕ} (F : Frame G a m s) :=
  ∀ x y : Wrd G s, ∃ (u : Fin a) (i : Fin m), (F.slots u).x = x ∧ (F.slots u).y i = y

def FrameOK (n : I → ℕ) (e : I → Val) {a m s : I → ℕ} (F : ∀ i, Frame G (a i) (m i) (s i)) : Prop :=
  ∀ {J : Type} (p : J → I) {env : J → Val} (u : ∀ j, Fin (a (p j))),
    Fast (n ∘ p) env (e ∘ p) → FastN (n ∘ p) env (fun j => (u j).val) →
      SlotOK (n ∘ p) env (fun j => (F (p j)).slots (u j))

def FrameGoal : Prop := ∀ (a b : ℕ) {G I : Type} [Fintype G] [AddCommGroup G]
    (half : G → G), (∀ x, half x + half x = x) →
    (∃ h : Bits a → Bits b → G, (∀ z, ∃ u v, h u v = z) ∧
      ∀ u v, ∃ S : Finset G, S.card ≤ massBit u * massBit v ∧
        ∀ i j, h i j + h (i+u) (j+v) ∈ S) →
    3^(a+b) ≤ (2^b)^2 →
    ∀ {n s : I → ℕ} {e : I → Val} (f : ∀ i, Wrd (Bits a) (s i) → Wrd (Bits b) (s i)),
    Short n s → FastN n e s →
    (∀ i u v, f i (u+v) = f i u + f i v) →
    (∀ i, (2^b)^(s i) * (∑ u : Wrd (Bits a) (s i), if u = 0 then 0 else
        massWord u * massWord (f i u)) ≤ (3^(a+b))^(s i)) →
    (∀ {J : Type} (p : J → I) {env : J → Val} (u : ∀ j, Wrd (Bits a) (s (p j))),
        Fast (n ∘ p) env (e ∘ p) → FastV (n ∘ p) env u → FastV (n ∘ p) env (fun j => f (p j) (u j))) →
    ∃ F : ∀ i, Frame G ((card G * 2^b)^s i) ((2^a)^s i) (s i),
      FrameOK n e F ∧ (∀ i, covers (F i)) ∧ ∀ i, crosses (F i) ≤ (card G * 2^b)^s i

variable (D : Jobs G E C s) (F : Slot G m s) (δ : Fin m → Wrd C s)

def tint (i j : Fin m) (u t : Wrd E s) :=
  (D 0).f F.x u + (D 0).g (F.y j) (u-t) - (D t).tag (F.x + F.y i)

def entry (i j : Fin m) (u t : Wrd E s) : ℤ :=
  if tint D F i j u t = δ i - δ j then (D 0).wf F.x u * (D 0).wg (F.y j) (u-t) else 0

def total (i : Fin m) (t : Wrd E s) := ∑ j, ∑ u, entry D F δ i j u t
def corr (i : Fin m) (t : Wrd E s) := ∑ j, if i=j then 0 else ∑ u, entry D F δ i j u t

def Access (n : I → ℕ) (e : I → Val) {m s : I → ℕ} (A : ∀ i, Fin (m i) → Wrd E (s i) → ℤ) : Prop :=
  ∀ {J : Type} (p : J → I) {d : J → Val} (r : ∀ j, Fin (m (p j))) (t : ∀ j, Wrd E (s (p j))),
    Fast (n ∘ p) d (e ∘ p) → FastN (n ∘ p) d (fun j => (r j).val) → FastV (n ∘ p) d t →
      FastZ (n ∘ p) d (fun j => A (p j) (r j) (t j))

def FullGoal : Prop := ∀ {G E C I : Type} [Fintype G] [Fintype E] [Fintype C]
    [AddCommGroup G] [AddCommGroup E] [AddCommGroup C] [DecidableEq E] [DecidableEq C]
    {q R : ℕ}, Cheap (fun x y z : E => if x + y = z then 1 else 0) q →
    Cheap (fun x y z : C => if x + y = z then 1 else 0) R → 0 < q → 0 < R →
    ∀ {n s m : I → ℕ} {e : I → Val} (D : ∀ i, Jobs G E C (s i)) (F : ∀ i, Slot G (m i) (s i))
    (δ : ∀ i, Fin (m i) → Wrd C (s i)), Short n s → FastN n e s → Poly n m → FastN n e m →
    JobsOK n e D → SlotOK n e F → ListOK n e (fun i j => vec (δ i j)) →
    ∃ d, Can n e (fun i => (card E * card C)^(s i) + (q*R)^(s i) + m i * card E ^ (s i)) d ∧
      Access n d (fun i => total (D i) (F i) (δ i))

end Boost.Mid
