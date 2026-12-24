/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.Pricing

noncomputable section
open scoped Classical
namespace Boost.Joint
open Offset
open Fintype (card)

structure Scene (K H : Type) (L p r c m s : ℕ) where
  P : Plan (K × H) L m s
  D : Jobs (K × H) (Vec p r) (Vec p c) s
  a : Wrd (K × H) s
  b : Wrd (K × H) s
  i : Fin m
  j : Fin m

variable {K H I : Type} [Fintype K] [Fintype H] [AddCommGroup K] [AddCommGroup H]
  {L p r c s m : ℕ} [Fact p.Prime]

abbrev Token (K : Type) (L p r s : ℕ) := Wrd (K × Cube L) s × Blocks p r s × Blocks p r s

def payload (z : Token K L p r s) := Val.pair (vec z.1) (.pair (vec z.2.1) (vec z.2.2))

namespace Scene

variable (F : Scene K H L p r c m s) (w : Fin L → K × H)

def tint (z : Wrd (K × Cube L) s) (a t : Blocks p r s) :=
  let x := leftAt w F.a z
  (F.D t).f x a + (F.D t).g (rightAt w F.P F.b F.j z) a -
    (F.D t).tag (x + rightAt w F.P F.b F.i z)

abbrev selected (v : Blocks p c s) := {z : Token K L p r s // F.tint w z.1 z.2.1 z.2.2 = v}

def exacts (v : Blocks p c s) :=
  ∑ z, ∑ a, ∑ t, if F.tint w z a t = v then 1 else (0 : ℕ)

def estimate (d : ℕ) (v : Blocks p c s) :=
  ∑ z, ∑ a, ∑ t, if view d (F.tint w z a t) = view d v then 1 else (0 : ℕ)

def width (cap : ℕ) := ∑ t, min (F.P.masks F.i t \ F.P.masks F.j t).card cap

def hidden (cap : ℕ) := ∏ t, Offset.miss cap (F.P.masks F.i t) (F.P.masks F.j t)

def normalCost (cap : ℕ) := (card K * card H * 2^cap * card (Vec p r))^s +
  card (Vec p r)^s * (F.hidden cap * (card K * card (Vec p r))^s)

def specialCost (cap l : ℕ) := F.hidden cap / (2^(bitD L + bitR L))^s * heavyTime p (l*s)

def rare (_cap u : ℕ) := 2^(F.width L) < p^(u*s)

end Scene

structure SceneOK (n : I → ℕ) (e : I → Val) {m s : I → ℕ}
    (F : ∀ i, Scene K H L p r c (m i) (s i)) : Prop where
  ss : Short n s
  fs : FastN n e s
  pm : Poly n m
  fm : FastN n e m
  plan : PlanOK n e (fun i => (F i).P)
  job : JobsOK n e (fun i => (F i).D)
  fa : FastV n e (fun i => (F i).a)
  fb : FastV n e (fun i => (F i).b)
  fi : FastN n e (fun i => (F i).i.val)
  sized : ∀ i, Sized (F i).P
  fj : FastN n e (fun i => (F i).j.val)

theorem SceneOK.pull {n m s : I → ℕ} {e : I → Val} {F : ∀ i, Scene K H L p r c (m i) (s i)}
    (h : SceneOK n e F) {J : Type} (u : J → I) {v : J → Val} (hv : Fast (n ∘ u) v (e ∘ u)) :
    SceneOK (n ∘ u) v (fun j => F (u j)) :=
  ⟨h.ss.comp u,Tensor.pullFast u hv h.fs,h.pm.comp u,Tensor.pullFast u hv h.fm,
    h.plan.pull u hv,h.job.pull u hv,Tensor.pullFast u hv h.fa,Tensor.pullFast u hv h.fb,
    Tensor.pullFast u hv h.fi,fun z => h.sized (u z),Tensor.pullFast u hv h.fj⟩

abbrev TList (n : I → ℕ) (e : I → Val) (t : I → ℕ) {s m : I → ℕ} (w : Fin L → K × H)
    (F : ∀ i, Scene K H L p r c (m i) (s i)) (v : ∀ i, Blocks p c (s i)) :=
  Listed n e t (fun i => (F i).selected w (v i)) (fun _ x => payload x.val)

def NormalGoal : Prop := ∀ {p r c L : ℕ} [Fact p.Prime]
    {K H : Type} [Fintype K] [Fintype H] [AddCommGroup K] [AddCommGroup H]
    (w : Fin L → K × H) (cap : ℕ) {I : Type} {n m s : I → ℕ} {e : I → Val}
    (F : ∀ i, Scene K H L p r c (m i) (s i)), SceneOK n e F →
    MassOK n e (fun i => (F i).normalCost cap) (fun i => (F i).exacts w) ∧
    ∀ (v : ∀ i, Blocks p c (s i)), FastV n e v →
      TList n e (fun i => (F i).normalCost cap + (F i).exacts w (v i)) w F v

def SpecialGoal : Prop := ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime] {r c d u l : ℕ},
    ∀ {L : ℕ} {K H : Type}
    [Fintype K] [Fintype H] [AddCommGroup K] [AddCommGroup H]
    (_ : Dimensions p r c d u l K H L) (w : Fin L → K × H) (cap : ℕ) {I : Type} {n m s : I → ℕ} {e : I → Val}
    (F : ∀ i, Scene K H L p r c (m i) (s i)), SceneOK n e F → (∀ i, (F i).rare cap u) →
    MassOK n e (fun i => (F i).specialCost cap l) (fun i => (F i).estimate w d) ∧
    ∀ (v : ∀ i, Blocks p c (s i)), FastV n e v →
      TList n e (fun i => (F i).specialCost cap l + p^(bill*(l*s i)) * (F i).exacts w (v i)) w F v

end Boost.Joint
