/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Phase.Trial

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Phase
open Mid (Bits)

structure Code where
  law : Law
  bits : Cost
  cnt : Cost

structure Encodes (u : Code) (L R k : ℕ) : Prop where
  fair : Fair u.law k
  low : ∀ j, j ≤ k → 1 ≤ (u.law k j)^L * 2^(u.bits k j)
  high : ∀ j, j ≤ k → (u.law k j)^L * 2^(u.bits k j) ≤ 2
  cnt : ∀ j, j ≤ k → (units u.law k j)^L * 2^(u.cnt k j) ≤ 2
  max : ∀ j, j ≤ k → u.bits k j ≤ R
  bound : ∀ j, j ≤ k → u.cnt k j ≤ R

variable {m n f : ℕ}

def trim (X : Fin m → Fin n) (u : Code) (L U V cap : ℕ) (x : Bits m) :=
  U*L+n ≤ toll X u.bits x ∧ V*L+n ≤ toll X u.cnt x ∧ toll X u.bits x ≤ cap

def retain (X : Fin m → Fin n) (u : Code) (L U V cap : ℕ) (x : Bits m) :=
  if trim X u L U V cap x then prob X u.law x else 0

def robust {m : ℕ} (r : ℕ) (x y : Bits m) :=
  (Finset.univ.filter fun j => x j ≠ y j).card ≤ 6*r

structure Room (X : Fin m → Fin n) (u : Code) (L R U V cap : ℕ) : Prop where
  code : ∀ i, Encodes u L R (size X i)
  whole : ((U*L+2*n:ℕ):ℚ) ≤ ∑ i, mean u.law u.bits (size X i)
  part : ((V*L+2*n:ℕ):ℚ) ≤ ∑ i, mean u.law u.cnt (size X i)
  upper : (∑ i, mean u.law u.bits (size X i)) + n ≤ (cap:ℚ)

def Counted : Prop := ProductMass → ∀ {m n L R U V cap : ℕ} (X : Fin m → Fin n) (u : Code),
    (∀ i, Encodes u L R (size X i)) → 0 < L →
    Supply X (retain X u L U V cap) U V ∧
    ∀ z, card {x // toll X u.bits x ≤ z*L} ≤ 2^z

def Close : Prop := ∀ {m f n R r : ℕ} (X : Fin m → Fin n) (Y : Fin f → Fin n)
    (a : Cost) (b : PairCost) (x x' : Bits m) (y y' : Bits f),
    (∀ i j, j ≤ size X i → a (size X i) j ≤ R) →
    (∀ i j k, j ≤ size X i → k ≤ size Y i → b (size X i) (size Y i) j k ≤ R) →
    robust r x x' → robust r y y' →
    toll X a x' ≤ toll X a x + 6*r*R ∧ sumCost X Y b x' y' ≤ sumCost X Y b x y + 12*r*R

def Typical : Prop := ProductMass → Tight → TightPair → Counted →
    ∀ {m f n L R U U' V cap cap' lim h : ℕ} (X : Fin m → Fin n) (Y : Fin f → Fin n)
      (u v : Code) (b : PairCost), 0 < L → 2^(h+20)*(R+1)^2 ≤ n →
      Room X u L R U V cap → Room Y v L R U' V cap' →
      (∀ i j k, j ≤ size X i → k ≤ size Y i → b (size X i) (size Y i) j k ≤ R) →
      (∑ i, joint u.law v.law b (size X i) (size Y i)) + n ≤ (lim:ℚ) →
      ∃ wx wy, Sufficient X wx U V ∧ Sufficient Y wy U' V ∧
        (∀ y, 0 < wy y → toll Y v.bits y ≤ cap') ∧
        Masked wy h (fun i : {x // 0 < wx x} => fun y => sumCost X Y b i.val y ≤ lim)

end Boost.Phase
