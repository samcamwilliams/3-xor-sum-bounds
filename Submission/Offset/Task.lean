/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.Bits
import Submission.Boost.TensorTime
import Submission.Boost.TensorLoop

noncomputable section
open scoped Classical
namespace Boost.Offset

abbrev Wrd (A : Type) (s : ℕ) := Fin s → A
abbrev Mask (L : ℕ) := Finset (Fin L)

structure Job (G E C : Type) (s : ℕ) where
  f : Wrd G s → Wrd E s → Wrd C s
  g : Wrd G s → Wrd E s → Wrd C s
  wf : Wrd G s → Wrd E s → ℤ
  wg : Wrd G s → Wrd E s → ℤ
  tag : Wrd G s → Wrd C s

structure Plan (G : Type) (L m s : ℕ) where
  masks : Fin m → Wrd (Mask L) s
  offsets : Fin m → Wrd G s

variable {G E C K H A I : Type} {L m s : ℕ}

section
variable [AddCommGroup G] [AddCommGroup C] [Fintype E] (D : Job G E C s)

def Job.count (x y : Wrd G s) : ℤ :=
  ∑ a, if D.f x a + D.g y a = D.tag (x+y) then D.wf x a * D.wg y a else 0

end

section
variable [AddCommGroup K] [AddCommGroup H]
  (w : Fin L → K × H) (P : Plan (K × H) L m s)

def leftAt (a : Wrd (K × H) s) (z : Wrd (K × Cube L) s) : Wrd (K × H) s :=
  a - chart w ∘ z

def rightAt (b : Wrd (K × H) s) (i : Fin m) (z : Wrd (K × Cube L) s) : Wrd (K × H) s :=
  b + P.offsets i + fun t => wing w (P.masks i t) (z t)

variable [AddCommGroup C] [Fintype E] (D : Job (K × H) E C s)
    (a b : Wrd (K × H) s) (δ : Fin m → Wrd C s)

def hit (i j : Fin m) (z : Wrd (K × Cube L) s) (u : Wrd E s) : Prop :=
  D.f (leftAt w a z) u + D.g (rightAt w P b j z) u + δ j =
    D.tag (leftAt w a z + rightAt w P b i z) + δ i

def entry (i j : Fin m) (z : Wrd (K × Cube L) s) (u : Wrd E s) : ℤ :=
  if hit w P D a b δ i j z u then D.wf (leftAt w a z) u * D.wg (rightAt w P b j z) u else 0

def dense (i : Fin m) (z : Wrd (K × Cube L) s) : ℤ :=
  ∑ j, ∑ u, entry w P D a b δ i j z u

def correction (i : Fin m) (z : Wrd (K × Cube L) s) : ℤ :=
  ∑ j, if i = j then 0 else ∑ u, entry w P D a b δ i j z u

end

variable [Fintype G] [Fintype E] [Fintype C] [Fintype A]

def ListOK (n : I → ℕ) (e : I → Val) {m : I → ℕ} (f : ∀ i, Fin (m i) → Val) : Prop :=
  ∀ ⦃J : Type⦄ (p : J → I) {d : J → Val} (r : ∀ j, Fin (m (p j))),
    Fast (n ∘ p) d (e ∘ p) → FastN (n ∘ p) d (fun j => (r j).val) →
    Fast (n ∘ p) d (fun j => f (p j) (r j))

def AnswersOK (n : I → ℕ) (e : I → Val) {m s : I → ℕ}
    (f : ∀ i, Fin (m i) → Wrd A (s i) → ℤ) : Prop :=
  ∀ ⦃J : Type⦄ (p : J → I) {d : J → Val} (r : ∀ j, Fin (m (p j))) (z : ∀ j, Wrd A (s (p j))),
    Fast (n ∘ p) d (e ∘ p) → FastN (n ∘ p) d (fun j => (r j).val) → FastV (n ∘ p) d z →
    FastZ (n ∘ p) d (fun j => f (p j) (r j) (z j))

def TableOK (n : I → ℕ) (e : I → Val) {s : I → ℕ}
    (f : ∀ i, Wrd G (s i) → Wrd E (s i) → Val) : Prop :=
  ∀ ⦃J : Type⦄ (p : J → I) {d : J → Val} (x : ∀ j, Wrd G (s (p j))) (y : ∀ j, Wrd E (s (p j))),
    Fast (n ∘ p) d (e ∘ p) → FastV (n ∘ p) d x → FastV (n ∘ p) d y →
    Fast (n ∘ p) d (fun j => f (p j) (x j) (y j))

structure JobOK (n : I → ℕ) (e : I → Val) {s : I → ℕ} (D : ∀ i, Job G E C (s i)) : Prop where
  f : TableOK n e (fun i x y => vec ((D i).f x y))
  g : TableOK n e (fun i x y => vec ((D i).g x y))
  wf : TableOK n e (fun i x y => .num ((D i).wf x y))
  wg : TableOK n e (fun i x y => .num ((D i).wg x y))
  tag : ∀ {J : Type} (p : J → I) {d : J → Val} (x : ∀ j, Wrd G (s (p j))),
    Fast (n ∘ p) d (e ∘ p) → FastV (n ∘ p) d x →
    FastV (n ∘ p) d (fun j => (D (p j)).tag (x j))
  bound : ∃ b, Poly n b ∧ ∀ i x y, ((D i).wf x y).natAbs ≤ b i ∧ ((D i).wg x y).natAbs ≤ b i

structure PlanOK (n : I → ℕ) (e : I → Val) {m s : I → ℕ}
    (P : ∀ i, Plan G L (m i) (s i)) : Prop where
  masks : ListOK n e (fun i r => vec ((P i).masks r))
  offsets : ListOK n e (fun i r => vec ((P i).offsets r))

end Boost.Offset
