/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.Words
import Submission.Offset.ShiftDefs

noncomputable section
open scoped Classical
namespace Boost.Offset

structure Duel (C : Type) (s : ℕ) where
  a : ℕ
  b : ℕ
  X : Fin a → ℕ
  Y : Fin b → ℕ
  l : Fin a → Wrd C s
  r : Fin b → Wrd C s

variable {C I : Type} {s m : ℕ}

def Duel.work (D : Duel C s) := D.a + D.b

def Duel.hist [Fintype C] [Sub C] (D : Duel C s) := diff D.X D.Y D.l D.r

def offSum (f : Fin m → Fin m → ℕ) := ∑ i, ∑ j, if i = j then 0 else f i j

def duelWork (R : Fin m → Fin m → Duel C s) := offSum fun i j => (R i j).work

def duelHits [Fintype C] [Sub C] (R : Fin m → Fin m → Duel C s) (δ : Fin m → Wrd C s) :=
  offSum fun i j => (R i j).hist (δ i - δ j)

def duelMass [Fintype C] [Sub C] (R : Fin m → Fin m → Duel C s) :=
  offSum fun i j => ∑ z, (R i j).hist z

structure DuelOK [Fintype C] (n : I → ℕ) (e : I → Val) {s : I → ℕ}
    (T : ∀ i, Duel C (s i)) : Prop where
  fa : FastN n e (fun i => (T i).a)
  pa : Poly n (fun i => (T i).a)
  fb : FastN n e (fun i => (T i).b)
  pb : Poly n (fun i => (T i).b)
  fx : FastN (n ∘ Sigma.fst) (ext e (fun i => (T i).a)) (fun j => (T j.1).X j.2)
  px : Poly (n ∘ Sigma.fst) (fun j : Idx (fun i => (T i).a) => (T j.1).X j.2)
  fy : FastN (n ∘ Sigma.fst) (ext e (fun i => (T i).b)) (fun j => (T j.1).Y j.2)
  py : Poly (n ∘ Sigma.fst) (fun j : Idx (fun i => (T i).b) => (T j.1).Y j.2)
  fl : FastV (n ∘ Sigma.fst) (ext e (fun i => (T i).a)) (fun j => (T j.1).l j.2)
  fr : FastV (n ∘ Sigma.fst) (ext e (fun i => (T i).b)) (fun j => (T j.1).r j.2)

def DuelsOK [Fintype C] (n : I → ℕ) (e : I → Val) {m s : I → ℕ}
    (R : ∀ i, Fin (m i) → Fin (m i) → Duel C (s i)) : Prop :=
  ∀ {J : Type} (p : J → I) {d : J → Val} (i j : ∀ z, Fin (m (p z))),
    Fast (n ∘ p) d (e ∘ p) → FastN (n ∘ p) d (fun z => (i z).val) →
    FastN (n ∘ p) d (fun z => (j z).val) → DuelOK (n ∘ p) d (fun z => R (p z) (i z) (j z))

end Boost.Offset
