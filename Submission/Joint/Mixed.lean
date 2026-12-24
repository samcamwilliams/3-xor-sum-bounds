/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.Meter
import Submission.Offset.AddRank
import Submission.Offset.KronBilin
import Submission.Offset.Words

noncomputable section
open scoped Classical
open Finset
namespace Boost.Joint
open Offset

abbrev Vec (p s : ℕ) := Fin s → ZMod p

variable {p s d : ℕ} [Fact p.Prime] {D : Domain}

def paint (C : Labels p D) (a : Wrd (Fin C.maps) s) (f g : Vec p s → Vec p d → ℤ)
    (z : Wrd D.W s) (v : Vec p d) : ℤ :=
  ∑ x : Wrd D.W s, ∑ y : Wrd D.W s, if (∀ j, x j ∈ D.src ∧ y j ∈ D.src ∧ D.add (x j) (y j) (z j))
    then ∑ b : Vec p d, ∑ c : Vec p d, if b + c = v then
      f (fun j => C.left (a j) (x j)) b * g (fun j => C.right (a j) (y j)) c else 0 else 0

def Tiny {I : Type} (n : I → ℕ) (e : I → Val) {s d : I → ℕ}
    (f : ∀ i, Vec p (s i) → Vec p (d i) → ℤ) : Prop :=
  (∀ i a b, (f i a b).natAbs ≤ 1) ∧ ∀ {J : Type} (u : J → I) {env : J → Val}
    (a : ∀ j, Vec p (s (u j))) (b : ∀ j, Vec p (d (u j))),
    Fast (n ∘ u) env (e ∘ u) → FastV (n ∘ u) env a → FastV (n ∘ u) env b →
    FastZ (n ∘ u) env (fun j => f (u j) (a j) (b j))

def mixTime (p cap bank extra s d J : ℕ) := (2*p)^d * (p^s + engineTime cap bank extra s J)

def MixGoal : Prop := ∀ {p : ℕ} [Fact p.Prime] {D : Domain} (C : Labels p D) (K : Engine D)
    {cap bank extra : ℕ}, 0 < bank → 0 < extra → Runs K cap bank extra →
    ∀ {I : Type} {n s d J : I → ℕ} {e : I → Val}
    (f g : ∀ i, Vec p (s i) → Vec p (d i) → ℤ)
    (a : ∀ i, Wrd (Fin C.maps) (s i)) (z : ∀ i, Fin (J i) → Wrd D.W (s i)),
    Short n s → Short n d → FastN n e s → FastN n e d → Poly n J → FastN n e J →
    Tiny n e f → Tiny n e g → FastV n e a → (∀ i q j, z i q j ∈ D.tgt) →
    FastV (n ∘ Sigma.fst) (ext e J) (fun j => z j.1 j.2) →
    Can n e (fun i => mixTime p cap bank extra (s i) (d i) (J i))
      (fun i => .tab (fun q : Fin (J i) => tabZ (paint C (a i) (f i) (g i) (z i q))))

end Boost.Joint
