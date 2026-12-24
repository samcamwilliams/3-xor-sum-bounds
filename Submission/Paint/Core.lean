/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Oracle
import Submission.Paint.Select
import Submission.Paint.Roster

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Paint
open Joint Offset Tensor Shell Turn Pocket Strip
open Mid (Bits)

set_option synthInstance.maxSize 1024
variable {G E U C I : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C]
  {f d h t o s J b p a l j : ℕ} [Fact p.Prime]

def join {A V : Type} (x : Wrd A s) (y : Wrd V s) : Wrd (A × V) s := fun i => (x i,y i)
def fst {A V : Type} (x : Wrd (A × V) s) := fun i => (x i).1
def snd {A V : Type} (x : Wrd (A × V) s) := fun i => (x i).2

structure Tint (G E U : Type) [AddCommGroup G] [AddCommGroup E] [AddCommGroup U] (s : ℕ) where
  lin : Wrd (G × E) s →+ Wrd U s
  bias : Wrd U s

def Tint.atPt (T : Tint G E U s) (x : Wrd G s) (e : Wrd E s) := T.lin (join x e) + T.bias

variable (D : Jobs G E (U × C) s) (T : Tint G E U s)

def red (x : Wrd G s) (e : Wrd E s) := fst ((D 0).f x e) + T.lin (join x e)
def blue (y : Wrd G s) (e : Wrd E s) := -(fst ((D 0).g y e) + T.atPt y (-e))
def ask (z : Wrd G s) (e : Wrd E s) := fst ((D e).tag z) + T.atPt z e

def film : Jobs G (E × U) C s := fun v => {
  f := fun x e => snd ((D 0).f x (fst e))
  g := fun y e => snd ((D 0).g y (fst (e-v)))
  wf := fun x e => if snd e = red D T x (fst e) then (D 0).wf x (fst e) else 0
  wg := fun y e => if snd (e-v) = blue D T y (fst (e-v)) then (D 0).wg y (fst (e-v)) else 0
  tag := fun z => snd ((D (fst v)).tag z) }

def Canonical (B : Board G (E × U) f d h t o) (K : G × E × U → RBits f d) :=
  ∀ u, (B.word u).1 = K (B.R (B.word u).1)

variable [Fintype G] [Fintype E] [Fintype U] [Fintype C]

structure TintOK (n s : I → ℕ) (e : I → Val) (T : ∀ i, Tint G E U (s i)) : Prop where
  bias : FastV n e (fun i => (T i).bias)
  lin : ∀ {Y : Type} (p : Y → I) {env : Y → Val} (x : ∀ j, Wrd (G × E) (s (p j))),
    Fast (n ∘ p) env (e ∘ p) → FastV (n ∘ p) env x →
    FastV (n ∘ p) env (fun j => (T (p j)).lin (x j))

variable (B : Board G (E × U) f d h t o) (K : G × E × U → RBits f d)

def okRow (w : RBits f d) := w = K (B.R w)

def selected (w : Wrd (Body f d) s) :=
  (∀ i, okRow B K (w i).1) ∧
  (fun i => (B.R (w i).1).2.2) = ask D T (fun i => (B.R (w i).1).1) (fun i => (B.R (w i).1).2.1)

def wanted (u : Trip G (E × U) s) :=
  snd (τAt u) = ask D T (xAt u + yAt u) (fst (τAt u))

abbrev Faces (s : ℕ) := {w : Wrd (Body f d) s // ∀ i, okRow B K (w i).1}
abbrev Tests (L : Flag h J) (b s : ℕ) := Off L b s × Faces B K s × Wrd E s
abbrev Keys (L : Flag h J) (b s : ℕ) := RowsOf.Side L b s B.rotor.compat

variable {L : Flag h J}

def arrival (w : Wrd (Body f d) s) := fun i => B.R (w i).1

def after (x : Tests B K L b s) : Wrd (Body f d) s :=
  fun i => B.rotor.run (x.1.val i) (x.2.1.val i)

def site (r : Wrd (G × E × U) s) := join (fst r) (fst (snd r))

def req (r : Wrd (G × E × U) s) := snd (snd r) - fst ((D (fst (snd r))).tag (fst r))

def bill (w : Wrd (Body f d) s) (e : Wrd E s) :=
  let y := B.K ∘ w
  let r := arrival B w
  snd (snd r) - (fst ((D 0).f (fst r-y) (fst (snd r)+e)) + fst ((D 0).g y e))

def addr (A : (G × E) ≃+ Vec p a) (x : Wrd (G × E) s) : Vec p (a*s+1) :=
  Fin.snoc (Packing.unpack (A ∘ x)) (1 : ZMod p)

def encoded (A : (G × E) ≃+ Vec p a) (M : Rows p (l*s) (a*s+1)) : Tint G E (Vec p l) s where
  lin := {
    toFun := fun x => Bridge.pack (push M (addr A x - addr A 0))
    map_zero' := by funext i j; simp [Bridge.pack,push]
    map_add' := by
      intro x y
      have eq : addr A (x+y) - addr A 0 = (addr A x - addr A 0) + (addr A y - addr A 0) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [addr,Packing.unpack]
      rw [eq,BasisSearch.push_add]; rfl }
  bias := Bridge.pack (push M (addr A 0))

def passes [Roster B] (w : Wrd (Body f d) s) := ∀ i, SelectedSource B (w i)

def sieved [Roster B] (z : Keys B L b s) := ∀ i, Sieve B (z.1.val i) (z.2.val i)

abbrev Trials [Roster B] (L : Flag h J) (b s : ℕ) :=
  {x : Tests B K L b s // passes B (after B K x)}

abbrev Singles [Roster B] (L : Flag h J) (b s : ℕ) := {z : Keys B L b s // sieved B z}

def contest (B : Board G (E × Vec p l) f d h t o) [Roster B] (K : G × E × Vec p l → RBits f d)
    (L : Flag h J) (b : ℕ) (A : (G × E) ≃+ Vec p a) (D : Jobs G E (Vec p l × C) s) :
    Contest (Trials B K L b s) (Singles B L b s) p (a*s) (l*s) where
  first x := addr A (site (arrival B x.val.2.1.val))
  second x := addr A (site (arrival B (after B K x.val)))
  right y := addr A (site (arrival B y.val.2.val))
  goal x := Packing.unpack (req D (arrival B x.val.2.1.val))
  want x := Packing.unpack (bill D B (after B K x.val) x.val.2.2)
  need y := Packing.unpack (req D (arrival B y.val.2.val))
  one := by intro x; simp [addr]
  two := by intro x; simp [addr]
  last := by intro y; simp [addr]

end Boost.Paint
