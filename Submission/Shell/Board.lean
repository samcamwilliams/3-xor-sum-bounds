/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Boxes
import Submission.Shell.Pass
import Submission.Pocket.Defs

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell
open Joint Offset Turn Pocket
open Mid (Bits)

abbrev Point (G E : Type) := (G × E) × G

variable {G E : Type} [AddCommGroup G] [AddCommGroup E]
  {f d h t o J s : ℕ}

structure Board (G E : Type) [AddCommGroup G] [AddCommGroup E] (f d h t o : ℕ) where
  rotor : Rotor f d h
  R : RBits f d → G × E
  K : Body f d → G
  sep : Separate rotor R t
  see : Septs h → Body f d → G
  seen : ∀ a w, K (rotor.run a w) = see a (view rotor a w)
  unit : Septs h → Septs t → Bits f → G
  base : Septs h → Body f d → G
  split : ∀ a w, K w = unit a (sep.tag w.1) (sep.mask a w) + base a (view rotor a w)
  rep : Fin o → Body f d
  loc : Point G E → Fin o × Septs h
  read : ∀ u, let w := rotor.run (loc u).2 (rep (loc u).1)
              (((R w.1).1 - K w, (R w.1).2), K w) = u

structure Flag (h J : ℕ) where
  C : Fin (J+1) → Finset (Septs h)
  slot : Fin (J+1) → Septs h → Septs h
  zero : C 0 = {0}
  mono : Monotone C
  last : C (Fin.last J) = Finset.univ
  eq : ∀ r x y, slot r x = slot r y ↔ x-y ∈ C r

variable (B : Board G E f d h t o)

def Board.pt (w : Body f d) : Point G E :=
  (((B.R w.1).1 - B.K w,(B.R w.1).2),B.K w)

def Board.word (u : Point G E) := B.rotor.run (B.loc u).2 (B.rep (B.loc u).1)

@[simp] theorem Board.pt_word (u : Point G E) : B.pt (B.word u) = u := B.read u

def Board.dual (a : Septs h) :=
  Finset.univ.image fun w => (B.sep.tag w.1,B.sep.mask a w)

def Board.partner (a : Septs h) (u : Point G E) := B.pt (B.rotor.run a (B.word u))

def Board.mark (a : Septs h) (w : Body f d) : Prop :=
  B.word (B.pt w) = w ∧ B.loc (B.pt (B.rotor.run a w)) =
    ((B.loc (B.pt w)).1,a + (B.loc (B.pt w)).2)

def Board.atSlot (L : Flag h J) (r : Fin (J+1)) (u : Point G E) :=
  ((B.loc u).1,L.slot r (B.loc u).2)

abbrev Trip (G E : Type) (s : ℕ) := Wrd (Point G E) s

def xAt (u : Trip G E s) : Wrd G s := fun j => (u j).1.1
def yAt (u : Trip G E s) : Wrd G s := fun j => (u j).2
def τAt (u : Trip G E s) : Wrd E s := fun j => (u j).1.2

def trip (x y : Wrd G s) (τ : Wrd E s) : Trip G E s := fun j => ((x j,τ j),y j)

variable {C : Type} [AddCommGroup C] (D : Jobs G E C s) (S : Trip G E s →+ Wrd C s)

def target (u : Trip G E s) := (D (τAt u)).tag (xAt u + yAt u) + S u

def equal (u v : Trip G E s) (w : Wrd E s) :=
  (D 0).f (xAt v) (τAt v + w) + (D 0).g (yAt v) w + S v = target D S u

def weight (v : Trip G E s) (w : Wrd E s) :=
  (D 0).wf (xAt v) (τAt v + w) * (D 0).wg (yAt v) w

def term (u v : Trip G E s) (w : Wrd E s) : ℤ :=
  if equal D S u v w then weight D v w else 0

variable [Fintype G] [Fintype E] (L : Flag h J) (b : ℕ)

def box (r : Wrd (Fin (J+1)) s) (u : Trip G E s) : ℤ :=
  ∑ v : Trip G E s, if (∀ j, B.atSlot L (r j) (v j) = B.atSlot L (r j) (u j)) then
    ∑ w, term D S u v w else 0

def full (u : Trip G E s) := ∑ r, coef (b*s) r * box B D S L r u

def live (a : Wrd (Septs h) s) : Prop := a ≠ 0 ∧ boxFun L.C (b*s) a ≠ 0

abbrev Off (L : Flag h J) (b s : ℕ) := {a : Wrd (Septs h) s // live L b a}

def corr (u : Trip G E s) : ℤ :=
  ∑ a : Off L b s, if ∀ j, B.mark (a.val j) (B.word (u j)) then
    boxFun L.C (b*s) a.val * ∑ w, term D S u (fun j => B.partner (a.val j) (u j)) w else 0

end Boost.Shell
