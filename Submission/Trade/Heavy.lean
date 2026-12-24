/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Trade.Light

noncomputable section
open scoped Classical
open Finset
namespace Boost.Trade
open Boost.Joint
variable [Tariff]

variable {p d j : ℕ} [Fact p.Prime]

def leftN : ℕ := 9 * 10^39
def rightN : ℕ := 9 * 10^39
def bill : ℕ := save + 1000 * 10^30
def lastT := spanN - bill
def foldLimit (p s : ℕ) := p^((spanN-save+gap)*s)
def capT (p k s : ℕ) := p^((room k-save)*s)
def heavyTime (p s : ℕ) := p^((spanN-cutback*gap)*s)
def outTime (p s L : ℕ) := heavyTime p s + p^(bill*s)*L

def freq (G : Rows p j d) (A B : Finset (Vec p d)) (x : Vec p j) :=
  ((A ×ˢ B).filter fun ab => push G ab.1 + push G ab.2 = x).card

def loadSum (G : Rows p j d) (A B T : Finset (Vec p d)) := ∑ x ∈ T, freq G A B (push G x)

def foldScore (_k _s : ℕ) (A B T : Finset (Vec p d)) (G : Rows p j d) :=
  loadSum G A B T

structure Eligible (p k s : ℕ) (A B T : Finset (Vec p d)) : Prop extends Valid p k s where
  a : A.card ≤ p^(leftN*s)
  b : B.card ≤ p^(rightN*s)
  ab : A.card * B.card ≤ p^(spanN*s)
  t : T.card ≤ capT p k s

def FoldScoreGoal : Prop := ∀ {p k : ℕ} [Fact p.Prime] {I : Type} {n d s j : I → ℕ} {e : I → Val}
    (A B T : ∀ i, Finset (Vec p (d i))) (G : ∀ i, Rows p (j i) (d i)),
    Short n d → FastN n e d → Short n s → FastN n e s →
    (∀ i, Eligible p k (s i) (A i) (B i) (T i)) →
    VList n e (fun i => lightTime p (s i)) A → VList n e (fun i => lightTime p (s i)) B →
    VList n e (fun i => lightTime p (s i)) T → MatrixOK n d e j G → (∀ i, j i ≤ room k*s i) →
    Can n e (fun i => lightTime p (s i)) (fun i => .nat (foldScore k (s i) (A i) (B i) (T i) (G i)))

def FoldGoal : Prop := ∀ {p k : ℕ} [Fact p.Prime] {I : Type} {n d s : I → ℕ} {e : I → Val}
    (A B T : ∀ i, Finset (Vec p (d i))),
    Short n d → FastN n e d → Short n s → FastN n e s →
    (∀ i, Eligible p k (s i) (A i) (B i) (T i)) →
    VList n e (fun i => lightTime p (s i)) A → VList n e (fun i => lightTime p (s i)) B →
    VList n e (fun i => lightTime p (s i)) T →
    ∃ G : ∀ i, Rows p (room k*s i) (d i),
      (∀ i, (hits (A i) (B i) (T i)).card ≤ p^(lastT*s i) →
        foldScore k (s i) (A i) (B i) (T i) (G i) ≤ foldLimit p (s i)) ∧
      Can n e (fun i => lightTime p (s i)) (fun i => matrix (G i))

def HeavyGoal : Prop := ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime] {I : Type} {n d s : I → ℕ}
    {e : I → Val} (A B T : ∀ i, Finset (Vec p (d i))),
    Short n d → FastN n e d → Short n s → FastN n e s →
    (∀ i, powerM ≤ s i) → (∀ i, (A i).card ≤ p^(leftN*s i)) → (∀ i, (B i).card ≤ p^(rightN*s i)) →
    (∀ i, (A i).card * (B i).card ≤ p^(spanN*s i)) →
    (∀ i, (T i).card ≤ capT p baseK (s i)) →
    VList n e (fun i => heavyTime p (s i)) A → VList n e (fun i => heavyTime p (s i)) B →
    VList n e (fun i => heavyTime p (s i)) T →
    HList n e (fun i => outTime p (s i) (hits (A i) (B i) (T i)).card) A B T

end Boost.Trade
