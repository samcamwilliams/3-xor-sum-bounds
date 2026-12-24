/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Lock.Stretch
import Submission.Lock.Leftover
import Submission.Lock.Score

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Phase
open Mid (Bits)
open Joint (Vec)
open Lock

variable {m n a b h p : ℕ} [Fact p.Prime]

def counts {M S : Type} [Fintype M] (f : M → S) (x : M → ZMod 2) (i : S) :=
  weight (T := {j // f j = i}) (fun j => x j.val)

structure Supply {M S : Type} [Fintype M] (f : M → S) (w : (M → ZMod 2) → ℚ)
    (U V : ℕ) : Prop where
  nn : ∀ x, 0 ≤ w x
  small : ∀ x, w x * 2^U ≤ 1
  fiber : ∀ c : S → ℕ, (∑ x, if counts f x = c then w x else 0) * 2^V ≤ 1

structure Sufficient {M S : Type} [Fintype M] (f : M → S) (w : (M → ZMod 2) → ℚ)
    (U V : ℕ) : Prop extends Supply f w U V where
  high : 1 ≤ 2 * ∑ x, w x
  low : (∑ x, w x) ≤ 1

def Masked {M X : Type} [Fintype M] (w : (M → ZMod 2) → ℚ) (h : ℕ)
    (ok : X → (M → ZMod 2) → Prop) :=
  ∀ i, (∑ x, if ok i x then 0 else w x) * 2^(h+10) ≤ 1

def Ready {M S X : Type} [Fintype M] (f : M → S) (b h : ℕ)
    (ok : X → (M → ZMod 2) → Prop) (L : S → Vec p a) (T : M → Vec p b) :=
  ∀ i, card {z : Vec p a × Vec p b // ¬∃ x, ok i x ∧ core f L T x = z} * 2^h ≤ card (Vec p a × Vec p b)

def Weighted : Prop := ∀ {M S X : Type} [Fintype M] [Fintype S] {U V p a b h : ℕ} [Fact p.Prime],
  7 ≤ p → ∀ (f : M → S) (w : (M → ZMod 2) → ℚ) (ok : X → (M → ZMod 2) → Prop),
  Sufficient f w U V → Masked w h ok → (∀ i, card {j // f j = i} ≤ 6) →
  p^(a+b)*2^(h+20) ≤ 2^U → p^a*2^(h+20) ≤ 2^V →
  card {l : (S → Vec p a) × (M → Vec p b) // ¬ Ready f b h ok l.1 l.2} * 16 ≤
    card ((S → Vec p a) × (M → Vec p b))

def mainpart (f : Fin m → Fin n) (q : Fin n → Prop) (x : Bits m) :=
  fun j : {j // q (f j)} => x j.val

def shorten (f : Fin m → Fin n) (q : Fin n → Prop) (w : Bits m → ℚ)
    (y : {j // q (f j)} → ZMod 2) := ∑ x, if mainpart f q x = y then w x else 0

def cutOK {X : Type} (f : Fin m → Fin n) (q : Fin n → Prop) (w : Bits m → ℚ)
    (ok : X → Bits m → Prop) (i : X) (y : {j // q (f j)} → ZMod 2) :=
  ∃ x, 0 < w x ∧ ok i x ∧ mainpart f q x = y

def Shortened : Prop := ∀ {m n r U V h : ℕ} {X : Type} (f : Fin m → Fin n) (q : Fin n → Prop)
    (w : Bits m → ℚ) (ok : X → Bits m → Prop),
    card {i // ¬q i} = r → (∀ i, card {j // f j = i} ≤ 6) → Sufficient f w U V → Masked w h ok →
    Sufficient (inside f q) (shorten f q w) (U-6*r) (V-6*r) ∧
    Masked (shorten f q w) h (cutOK f q w ok)

def Hits {X : Type} (b r : ℕ) (f : Fin m → Fin n) (w : Bits m → ℚ) (ok : X → Bits m → Prop)
    (L : Fin n → Vec p a) :=
  ∃ T : Fin m → Vec p b, ∀ i z, ∃ x y : Bits m, 0 < w x ∧ ok i x ∧
    (Finset.univ.filter (fun j => x j ≠ y j)).card ≤ 6*r ∧ (tally L f y,tally T id y) = z

def Wide : Prop := ∀ {m n r p a b h : ℕ} [Fact p.Prime] {X : Type} [Fintype X]
    (f : Fin m → Fin n) (q : Fin n → Prop) (w : Bits m → ℚ) (ok : X → Bits m → Prop),
    card {i // ¬q i} = r → (∀ i, card {j // f j = i} ≤ 6) → Function.Surjective f →
    card X * card (Vec p a × Vec p b) * 16 ≤ 2^(h*r) →
    (let S := {i // q i}; let M := {j // q (f j)}
     card {l : (S → Vec p a) × (M → Vec p b) //
       ¬Ready (inside f q) b h (cutOK f q w ok) l.1 l.2} * 16 ≤ card ((S → Vec p a) × (M → Vec p b))) →
    card {L : Fin n → Vec p a // ¬Hits b r f w ok L} * 8 ≤ card (Fin n → Vec p a)

end Boost.Phase
