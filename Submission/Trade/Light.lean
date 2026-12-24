/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Trade.Stages
import Submission.Joint.ListMore

noncomputable section
open scoped Classical
open Finset
namespace Boost.Trade
open Boost.Joint
variable [Tariff]

variable {I : Type} {p k d j : ℕ} [Fact p.Prime]

abbrev Group (p k s : ℕ) := Vec p (room k*s)
abbrev scoreTime (p s : ℕ) := p^((spanN-(cutback+20)*gap)*s)
abbrev lightTime (p s : ℕ) := p^((spanN-(cutback+10)*gap)*s)

def Knows (n : I → ℕ) (e : I → Val) {d : I → ℕ} (A : ∀ i, Finset (Vec p (d i))) : Prop :=
  ∀ {J : Type} (u : J → I) {r : J → Val} (x : ∀ z, Vec p (d (u z))),
    Fast (n ∘ u) r (e ∘ u) → FastV (n ∘ u) r x → FastP (n ∘ u) r (fun z => x z ∈ A (u z))

omit [Tariff] in
theorem Knows.pull {n : I → ℕ} {e : I → Val} {d : I → ℕ} {A : ∀ i, Finset (Vec p (d i))}
    (h : Knows n e A) {J : Type} (u : J → I) {r : J → Val} (hr : Fast (n ∘ u) r (e ∘ u)) :
    Knows (n ∘ u) r (fun z => A (u z)) := fun {_} v {_} x hv hx =>
  h (u ∘ v) x (Fast.comp hv (Fast.pull hr v)) hx

abbrev VList (n : I → ℕ) (e : I → Val) (t : I → ℕ) {d : I → ℕ}
    (A : ∀ i, Finset (Vec p (d i))) :=
  Listed n e t (fun i => ↥(A i)) (fun _ x => vec x.val)

def hits (A B T : Finset (Vec p d)) := (A ×ˢ B).filter fun xy => xy.1 + xy.2 ∈ T

abbrev HList (n : I → ℕ) (e : I → Val) (t : I → ℕ) {d : I → ℕ}
    (A B T : ∀ i, Finset (Vec p (d i))) := Listed n e t (fun i => ↥(hits (A i) (B i) (T i)))
  (fun _ xy => .pair (vec xy.val.1) (vec xy.val.2))

def boxVal (S : Scale p k) (q : Box S j d) := Val.pair (vec q.1) (.pair (vec q.2.1) (vec q.2.2))

structure Valid (p k s : ℕ) : Prop where
  large : 2^powerM ≤ p
  lo : baseK ≤ k
  hi : k ≤ lastK
  many : powerM ≤ s

def CellGoal : Prop := ∀ {p k : ℕ} [Fact p.Prime] (S : Scale p k)
    {I : Type} {n s j : I → ℕ} {e : I → Val} (A B T : ∀ i, Finset (Group p k (s i)))
    (G : ∀ i, Rows p (j i) (room k*s i)),
    Short n s → FastN n e s → (∀ i, Valid p k (s i)) → Knows n e A → Knows n e B →
    VList n e (fun i => scoreTime p (s i)) T → (∀ i, (T i).card ≤ p^((room k-save)*s i)) →
    MatrixOK n (fun i => room k*s i) e j G → (∀ i, Free (G i)) → (∀ i, j i ≤ room k*s i) →
    Listed n e (fun i => scoreTime p (s i)) (fun i => ↥(cells S (T i) (G i)))
      (fun i q => .pair (boxVal S q.val) (.nat (cell S (A i) (B i) (G i) q.val)))

def Narrow (S : Scale p k) (s : ℕ) (A B T : Finset (Group p k s))
    (G : Rows p (room k*s) (room k*s)) :=
  Free G ∧ ∀ q ∈ cells S T G, cell S A B G q ≤ p^(gap*s)

def NarrowGoal : Prop := ∀ {p k : ℕ} [Fact p.Prime] (S : Scale p k)
    {I : Type} {n s : I → ℕ} {e : I → Val} (A B T : ∀ i, Finset (Group p k (s i))),
    Short n s → FastN n e s → (∀ i, Valid p k (s i)) → Knows n e A → Knows n e B →
    VList n e (fun i => scoreTime p (s i)) T → (∀ i, (T i).card ≤ p^((room k-save)*s i)) →
    (∀ i x, x ∈ T i → degree (A i) (B i) x ≤ p^((k+2*gap)*s i)) →
    ∃ G : ∀ i, Rows p (room k*s i) (room k*s i), (∀ i, Narrow S (s i) (A i) (B i) (T i) (G i)) ∧
      Can n e (fun i => scoreTime p (s i)) (fun i => matrix (G i))

def RecoverGoal : Prop := ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime] {k : ℕ} (S : Scale p k)
    {I : Type} {n s : I → ℕ} {e : I → Val} (A B T : ∀ i, Finset (Group p k (s i)))
    (G : ∀ i, Rows p (room k*s i) (room k*s i)),
    Short n s → FastN n e s → (∀ i, Valid p k (s i)) → Knows n e A → Knows n e B →
    VList n e (fun i => scoreTime p (s i)) T → (∀ i, (T i).card ≤ p^((room k-save)*s i)) →
    MatrixOK n (fun i => room k*s i) e (fun i => room k*s i) G →
    (∀ i, Narrow S (s i) (A i) (B i) (T i) (G i)) →
    HList n e (fun i => lightTime p (s i)) A B T

def LightGoal : Prop := ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime] {k : ℕ}
    {I : Type} {n s : I → ℕ} {e : I → Val} (A B T : ∀ i, Finset (Group p k (s i))),
    Short n s → FastN n e s → (∀ i, Valid p k (s i)) →
    VList n e (fun i => lightTime p (s i)) A → VList n e (fun i => lightTime p (s i)) B →
    VList n e (fun i => scoreTime p (s i)) T → (∀ i, (T i).card ≤ p^((room k-save)*s i)) →
    (∀ i x, x ∈ T i → degree (A i) (B i) x ≤ p^((k+2*gap)*s i)) →
    HList n e (fun i => lightTime p (s i)) A B T

end Boost.Trade
