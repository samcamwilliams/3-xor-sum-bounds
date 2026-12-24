/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.ExceptDefs
import Submission.Offset.Join

noncomputable section
open scoped Classical
namespace Boost.Offset
open Tensor

structure Side (C A : Type) (s : ℕ) where
  len : ℕ
  key : Fin len → ℕ
  color : Fin len → Wrd C s
  data : Fin len → Wrd A s
  wt : Fin len → ℤ

variable {I J C A B Z : Type} {s m : ℕ}

def Side.duel (L : Side C A s) (R : Side C B s) : Duel C s :=
  ⟨L.len,R.len,L.key,R.key,L.color,R.color⟩

abbrev Sides (C A : Type) (m s : ℕ) := Fin m → Fin m → Side C A s

def duels (L : Sides C A m s) (R : Sides C B m s) : Fin m → Fin m → Duel C s :=
  fun i j => (L i j).duel (R i j)

def mixed (mix : A → B → Z) (x : Wrd A s) (y : Wrd B s) : Wrd Z s :=
  fun t => mix (x t) (y t)

def Side.answer [Sub C] (mix : A → B → Z) (L : Side C A s) (R : Side C B s)
    (c : Wrd C s) (z : Wrd Z s) : ℤ :=
  ∑ u, ∑ v, if L.key u = R.key v ∧ L.color u - R.color v = c ∧
    mixed mix (L.data u) (R.data v) = z then L.wt u * R.wt v else 0

def sideAnswers [Sub C] (mix : A → B → Z) (L : Sides C A m s) (R : Sides C B m s)
    (δ : Fin m → Wrd C s) (i : Fin m) (z : Wrd Z s) : ℤ :=
  ∑ j, if i = j then 0 else (L i j).answer mix (R i j) (δ i - δ j) z

variable [Fintype C] [Fintype A] [Fintype B]

structure SideOK (n : I → ℕ) (e : I → Val) {s : I → ℕ} (T : ∀ i, Side C A (s i)) : Prop where
  fl : FastN n e (fun i => (T i).len)
  pl : Poly n (fun i => (T i).len)
  fk : FastN (n ∘ Sigma.fst) (ext e (fun i => (T i).len)) (fun j => (T j.1).key j.2)
  pk : Poly (n ∘ Sigma.fst) (fun j : Idx (fun i => (T i).len) => (T j.1).key j.2)
  fc : FastV (n ∘ Sigma.fst) (ext e (fun i => (T i).len)) (fun j => (T j.1).color j.2)
  fd : FastV (n ∘ Sigma.fst) (ext e (fun i => (T i).len)) (fun j => (T j.1).data j.2)
  fw : FastZ (n ∘ Sigma.fst) (ext e (fun i => (T i).len)) (fun j => (T j.1).wt j.2)

def SidesOK (n : I → ℕ) (e : I → Val) {s m : I → ℕ} (T : ∀ i, Sides C A (m i) (s i)) : Prop :=
  ∀ {J : Type} (p : J → I) {d : J → Val} (i j : ∀ z, Fin (m (p z))),
    Fast (n ∘ p) d (e ∘ p) → FastN (n ∘ p) d (fun z => (i z).val) →
    FastN (n ∘ p) d (fun z => (j z).val) → SideOK (n ∘ p) d (fun z => T (p z) (i z) (j z))

variable {n s m : I → ℕ} {e : I → Val}

theorem SideOK.eval {T : ∀ i, Side C A (s i)} (h : SideOK n e T)
    (u : ∀ i, Fin (T i).len) (fu : FastN n e (fun i => (u i).val)) :
    FastN n e (fun i => (T i).key (u i)) ∧ Poly n (fun i => (T i).key (u i)) ∧
    FastV n e (fun i => (T i).color (u i)) ∧ FastV n e (fun i => (T i).data (u i)) ∧
    FastZ n e (fun i => (T i).wt (u i)) := by
  let p (i : I) : Idx (fun i => (T i).len) := ⟨i,u i⟩
  have he := Fast.pair Can.id fu
  exact ⟨Fast.comp he (Fast.pull h.fk p),h.pk.comp p,Fast.comp he (Fast.pull h.fc p),
    Fast.comp he (Fast.pull h.fd p),Fast.comp he (Fast.pull h.fw p)⟩

theorem duels_ok {L : ∀ i, Sides C A (m i) (s i)} {R : ∀ i, Sides C B (m i) (s i)}
    (hl : SidesOK n e L) (hr : SidesOK n e R) : DuelsOK n e (fun i => duels (L i) (R i)) := by
  intro J p d i j he fi fj
  have h := hl p i j he fi fj
  have g := hr p i j he fi fj
  exact ⟨h.fl,h.pl,g.fl,g.pl,h.fk,h.pk,g.fk,g.pk,h.fc,g.fc⟩

theorem SidesOK.pull {T : ∀ i, Sides C A (m i) (s i)} (h : SidesOK n e T)
    (p : J → I) {d : J → Val} (he : Fast (n ∘ p) d (e ∘ p)) :
    SidesOK (n ∘ p) d (fun j => T (p j)) := by
  intro K q env i j hd
  exact h (p ∘ q) i j (pullFast q hd he)

end Boost.Offset
