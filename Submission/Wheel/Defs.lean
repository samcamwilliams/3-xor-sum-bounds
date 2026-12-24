/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Mid.Frame
import Submission.Mid.Right

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Wheel
open Joint Offset Tensor
open Mid (Bits massBit massWord Found RightOK rightCount rhs)
open Mid.FrameBuild (decode bits_card)

abbrev Pair (f : ℕ) := Bits f × Bits f

structure Spin (f h : ℕ) where
  run : Bits h → Pair f → Pair f
  add : ∀ d e w, run (d+e) w = run d (run e w)
  zero : ∀ w, run 0 w = w

variable {a b f h s : ℕ}

def Spin.area (P : Spin f h) (d : Bits h) : ℕ :=
  (Finset.univ.image fun w : Pair f => (w.1, (P.run d w).2)).card

def SpinGoal : Prop := ∀ n : ℕ, 0 < n → ∃ P : Spin (4900*n) (2156*n),
  (∑ d, P.area d)^500 ≤ (2^(2156*n))^500 * 2^(781*(4900*n))

structure MapCode (a b h s : ℕ) where
  col : Wrd (Bits a) s → Wrd (Bits b) s
  tag : Wrd (Bits a) s → Wrd (Bits h) s
  col_add : ∀ u v, col (u+v) = col u + col v
  tag_add : ∀ u v, tag (u+v) = tag u + tag v

variable {G H E C I : Type} [Fintype G] [Fintype H] [Fintype E] [Fintype C]
  [AddCommGroup G] [AddCommGroup H] [AddCommGroup E] [AddCommGroup C]

def CodeOK (n : I → ℕ) (e : I → Val) {s : I → ℕ} (A : ∀ i, MapCode a b h (s i)) : Prop :=
  ∀ {J : Type} (p : J → I) {env : J → Val} (u : ∀ j, Wrd (Bits a) (s (p j))),
    Fast (n ∘ p) env (e ∘ p) → FastV (n ∘ p) env u →
    FastV (n ∘ p) env (fun j => (A (p j)).col (u j)) ∧
    FastV (n ∘ p) env (fun j => (A (p j)).tag (u j))

def charge (P : Spin f h) (A : MapCode a b h s) :=
  ∑ u, if u = 0 then 0 else massWord u * massWord (A.col u) * ∏ t, P.area (A.tag u t)

def CodeGoal : Prop := ∀ (a b : ℕ) {f h : ℕ} (P : Spin f h),
  3^(a+b) * (∑ d, P.area d) ≤ 2^(b+h) * (2^b * 2^(2*f)) →
  ∀ {I : Type} {n s : I → ℕ} {e : I → Val}, Short n s → FastN n e s →
  ∃ (d : I → Val) (A : ∀ i, MapCode a b h (s i)),
    Can n e (fun i => (2^(a+(b+h)))^(2*s i)) d ∧ Fast n d e ∧ CodeOK n d A ∧
    ∀ i, charge P (A i) ≤ (2^b * 2^(2*f))^s i

structure Slot (G : Type) (m s : ℕ) where
  x : Fin m → Wrd G s
  y : Fin m → Wrd G s

structure SlotOK (n : I → ℕ) (e : I → Val) {m s : I → ℕ} (F : ∀ i, Slot G (m i) (s i)) : Prop where
  x : ListOK n e (fun i j => vec ((F i).x j))
  y : ListOK n e (fun i j => vec ((F i).y j))

theorem SlotOK.pull {n s m : I → ℕ} {e : I → Val} {F : ∀ i, Slot G (m i) (s i)}
    (ok : SlotOK n e F) {J : Type} (p : J → I) {env : J → Val} (hr : Fast (n ∘ p) env (e ∘ p)) :
    SlotOK (n ∘ p) env (fun j => F (p j)) := ⟨ok.x.pull p hr,ok.y.pull p hr⟩

structure Frame (G : Type) (a m s : ℕ) where
  slots : Fin a → Slot G m s

variable {m k : ℕ}

def cross (F : Frame G k m s) (z y : Wrd G s) :=
  ∃ (u : Fin k) (i j : Fin m), i ≠ j ∧ (F.slots u).x i + (F.slots u).y i = z ∧ (F.slots u).y j = y

def crosses (F : Frame G k m s) : ℕ :=
  ∑ z : Wrd G s, ∑ y : Wrd G s, if cross F z y then 1 else 0

def covers (F : Frame G k m s) :=
  ∀ x y : Wrd G s, ∃ (u : Fin k) (i : Fin m), (F.slots u).x i = x ∧ (F.slots u).y i = y

def FrameOK (n : I → ℕ) (e : I → Val) {k m s : I → ℕ} (F : ∀ i, Frame G (k i) (m i) (s i)) : Prop :=
  ∀ {J : Type} (p : J → I) {env : J → Val} (u : ∀ j, Fin (k (p j))),
    Fast (n ∘ p) env (e ∘ p) → FastN (n ∘ p) env (fun j => (u j).val) →
      SlotOK (n ∘ p) env (fun j => (F (p j)).slots (u j))

def BankOK (n : I → ℕ) (e : I → Val) {k m s : I → ℕ}
    (D : ∀ i, Jobs G E C (s i)) (F : ∀ i, Frame G (k i) (m i) (s i)) : Prop :=
  ∀ {J : Type} (p : J → I) {env : J → Val} (z y : ∀ j, Wrd G (s (p j))),
    Fast (n ∘ p) env (e ∘ p) → FastV (n ∘ p) env z → FastV (n ∘ p) env y →
    (∀ j, cross (F (p j)) (z j) (y j)) → RightOK (n ∘ p) env (fun j => D (p j)) z y

variable (D : Jobs G E C s) (F : Slot G m s) (δ : Fin m → Wrd C s)

def tint (i j : Fin m) (u t : Wrd E s) :=
  (D 0).f (F.x j) u + (D 0).g (F.y j) (u-t) - (D t).tag (F.x i + F.y i)

def entry (i j : Fin m) (u t : Wrd E s) : ℤ :=
  if tint D F i j u t = δ i - δ j then (D 0).wf (F.x j) u * (D 0).wg (F.y j) (u-t) else 0

def total (i : Fin m) (t : Wrd E s) := ∑ j, ∑ u, entry D F δ i j u t
def corr (i : Fin m) (t : Wrd E s) := ∑ j, if i=j then 0 else ∑ u, entry D F δ i j u t

def Access (n : I → ℕ) (e : I → Val) {k m s : I → ℕ}
    (A : ∀ i, Fin (k i) → Fin (m i) → Wrd E (s i) → ℤ) : Prop :=
  ∀ {J : Type} (p : J → I) {d : J → Val} (w : ∀ j, Fin (k (p j))) (r : ∀ j, Fin (m (p j)))
    (t : ∀ j, Wrd E (s (p j))), Fast (n ∘ p) d (e ∘ p) → FastN (n ∘ p) d (fun j => (w j).val) →
    FastN (n ∘ p) d (fun j => (r j).val) → FastV (n ∘ p) d t →
      FastZ (n ∘ p) d (fun j => A (p j) (w j) (r j) (t j))

def ColdGoal : Prop := ∀ {G E C I : Type} [Fintype G] [Fintype E] [Fintype C]
    [AddCommGroup G] [AddCommGroup E] [AddCommGroup C] {n k m s : I → ℕ} {e : I → Val}
    (D : ∀ i, Jobs G E C (s i)) (F : ∀ i, Frame G (k i) (m i) (s i)),
    Short n s → FastN n e s → Poly n k → FastN n e k → (∀ i, 0 < k i) → Poly n m → FastN n e m →
    JobsOK n e D → FrameOK n e F → BankOK n e D F → card E ≤ card C →
    ∃ (d : I → Val) (δ : ∀ i, Fin (m i) → Wrd C (s i)),
      Can n e (fun i => k i * (m i ^ 2 * card E ^ s i)) d ∧ Fast n d e ∧
      ListOK n d (fun i j => vec (δ i j)) ∧ Access n d (fun i w => corr (D i) ((F i).slots w) (δ i))

abbrev Rooms (G : Type) (b f : ℕ) := G × Bits b × Pair f

def spinWord (P : Spin f h) (d : Wrd (Bits h) s) (W : Wrd (Pair f) s) :=
  fun t => P.run (d t) (W t)

def spinSlot (half : G → G) (J : Bits a → Bits b → G) (K : Bits f → H) (P : Spin f h)
    (A : MapCode a b h s) (X : Wrd G s) (v : Wrd (Bits b) s) (W : Wrd (Pair f) s) :
    Slot (G × H) ((2^a)^s) s where
  x r t :=
    let i := decode (bits_card a) s r
    let T := spinWord P (A.tag i) W t
    (X t,K T.1 - K T.2)
  y r t :=
    let i := decode (bits_card a) s r
    let T := spinWord P (A.tag i) W t
    (J (i t) ((v + A.col i) t) - half (X t),K T.2)

def make (half : G → G) (J : Bits a → Bits b → G) (K : Bits f → H) (P : Spin f h)
    (A : MapCode a b h s) : Frame (G × H) (card (Rooms G b f)^s) ((2^a)^s) s where
  slots w :=
    let u := Radix.all (A := Rooms G b f) s w
    spinSlot half J K P A (Prod.fst ∘ u) (Prod.fst ∘ Prod.snd ∘ u) (Prod.snd ∘ Prod.snd ∘ u)

def FrameGoal : Prop := ∀ {G H I : Type} [Fintype G] [Fintype H] [AddCommGroup G] [AddCommGroup H]
    {a b f h : ℕ} (half : G → G) (J : Bits a → Bits b → G) (K : Bits f → H) (P : Spin f h),
    (∀ x, half x + half x = x) → (∀ z, ∃ u v, J u v = z) → Function.Surjective K →
    (∀ u v, ∃ S : Finset G, S.card ≤ massBit u * massBit v ∧
      ∀ i j, J i j + J (i+u) (j+v) ∈ S) →
    ∀ {n s : I → ℕ} {e : I → Val} (A : ∀ i, MapCode a b h (s i)),
    Short n s → FastN n e s → CodeOK n e A →
    (∀ i, charge P (A i) ≤ (2^b * 2^(2*f))^s i) →
    FrameOK n e (fun i => make half J K P (A i)) ∧ (∀ i, covers (make half J K P (A i))) ∧
      ∀ i, crosses (make half J K P (A i)) ≤ card (Rooms G b f)^s i

end Boost.Wheel
