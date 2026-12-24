/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.Batch
import Submission.Joint.Code
import Submission.Offset.Local

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Joint
open Offset

variable {K H G E C I : Type} [Fintype K] [Fintype H] [Fintype G] [Fintype E] [Fintype C]
    [AddCommGroup K] [AddCommGroup H] [AddCommGroup G] [AddCommGroup C] [AddCommGroup E]
    {L cap B M T q r R : ℕ} {n m s : I → ℕ} {e : I → Val}

def active (L : ℕ) := L / 2

def Sized (P : Plan G L M T) := ∀ i t, (P.masks i t).card = active L

structure ChartScheme (w : Fin L → K × H) (S : Finset (Mask L)) (cap B : ℕ) : Prop where
  fixed : ∀ i ∈ S, i.card = active L
  ne : S.Nonempty
  sz : ∀ i ∈ S, ∀ j ∈ S, i.card = j.card
  row : ∀ i ∈ S, ∑ j ∈ S, Joint.miss cap i j ≤ S.card * B
  colAll : col (chart w) * card (K × H) ≤ 32 * card (K × Cube L) ^ 2
  colWing : ∀ i ∈ S, col (fun z => (chart w z, wing w i z)) ≤ 32 * card (K × Cube L)

theorem JobsOK.pull {D : ∀ i, Jobs G E C (s i)} (h : JobsOK n e D) {J : Type}
    (u : J → I) {r : J → Val} (hr : Fast (n ∘ u) r (e ∘ u)) :
    JobsOK (n ∘ u) r (fun z => D (u z)) := by
  exact ⟨fun {_} v {_} t hv ht => h.ok (u ∘ v) t (Tensor.pullFast v hv hr) ht,
    fun z => h.left (u z), fun z => h.right (u z),
    fun z => h.wleft (u z), fun z => h.wright (u z)⟩

def ResultOK (n : I → ℕ) (e : I → Val) {s m : I → ℕ} {Z : Type} [Fintype Z]
    (f : ∀ i, Wrd E (s i) → Fin (m i) → Wrd Z (s i) → ℤ) : Prop :=
  ∀ {J : Type} (u : J → I) {r : J → Val} (t : ∀ z, Wrd E (s (u z))),
    Fast (n ∘ u) r (e ∘ u) → FastV (n ∘ u) r t →
    AnswersOK (n ∘ u) r (fun z => f (u z) (t z))

def Panel (w : Fin L → K × H) (E C : Type) [Fintype E] [Fintype C] [AddCommGroup E]
    [AddCommGroup C] (cap B M T : ℕ) : Prop :=
  ∀ {I : Type} {n s : I → ℕ} {e : I → Val}
    (P : ∀ i, Plan (K × H) L (M ^ s i) (s i)) (D : ∀ i, Jobs (K × H) E C (s i))
    (a b : ∀ i, Wrd (K × H) (s i)),
    Short n s → FastN n e s → PlanOK n e P → JobsOK n e D → FastV n e a → FastV n e b →
    (∀ i, Joint.load cap (P i).masks ≤ (M ^ s i) ^ 2 * B ^ s i) →
    (∀ i, Sized (P i)) →
    ∃ out, Can n e (fun i => card E ^ s i * T ^ s i) out ∧ ResultOK n out (fun i t j z =>
      (D i t).count (leftAt w (a i) z) (rightAt w (P i) (b i) j z))

structure JetRates (K H E C : Type) [Fintype K] [Fintype H] [Fintype E] [Fintype C]
    [AddCommGroup E] [AddCommGroup C] [DecidableEq E] [DecidableEq C] (L cap B M T q r R : ℕ) : Prop where
  mass : card (K × H) ^ 2 ≤ M * card (K × Cube L)
  points : M * card (K × Cube L) ≤ T
  pairs : M ^ 2 ≤ T
  code : M ^ 4 ≤ T
  offsets : M ^ 2 * card (K × Cube L) ≤ T
  small : M ^ 2 * (card K * card H * 2^cap * card E) ≤ card E * T
  hits : M ^ 2 * (card K * 2^L * card E) ≤ card C * T
  scatter : M * card (Cube L × E) ≤ card E * T
  x : card (Dense.X K H E C) ≤ card E * T
  y : card (Dense.Y L E C) ≤ card E * T
  z : card ((K × Cube L) × E × C) ≤ card E * T
  rank : card (K × Cube L) * q * R ≤ card E * T
  posrank : Cheap (fun x y z : E => if x + y = z then 1 else 0) q
  color : Cheap (fun x y z : C => if x + y = z then 1 else 0) R
  qp : 0 < q
  Rp : 0 < R

variable {K H E C : Type} [Fintype K] [Fintype H] [Fintype E] [Fintype C]
    [AddCommGroup E] [AddCommGroup C] [DecidableEq E] [DecidableEq C] {L cap B M T q r R : ℕ}
    (h : JetRates K H E C L cap B M T q r R)

namespace JetRates

include h

theorem full (s : ℕ) : card ((K × H) × (K × H)) ^ s ≤ T ^ s := by
  rw [Fintype.card_prod,← sq]
  exact Nat.pow_le_pow_left (h.mass.trans h.points) s

theorem size (s : ℕ) : card (K × H) ^ (2*s) ≤ M^s * card (K × Cube L) ^ s := by
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left h.mass s

theorem grid (s : ℕ) : M^s * card (K × Cube L) ^ s ≤ T ^ s := by
  rw [← mul_pow]
  exact Nat.pow_le_pow_left h.points s

theorem grid_sq (s : ℕ) : (M^s)^2 * card (K × Cube L) ^ s ≤ T ^ s := by
  rw [pow_right_comm,← mul_pow]
  exact Nat.pow_le_pow_left h.offsets s

theorem square (s : ℕ) : (M^s)^2 ≤ T^s := by
  rw [pow_right_comm]
  exact Nat.pow_le_pow_left h.pairs s

theorem fourth (s : ℕ) : (M^s)^4 ≤ T^s := by
  rw [pow_right_comm]
  exact Nat.pow_le_pow_left h.code s

theorem first (s : ℕ) : (M^s)^2 * (card K * card H * 2^cap * card E)^s ≤ card E^s * T^s := by
  rw [pow_right_comm,← mul_pow,← mul_pow]
  exact Nat.pow_le_pow_left h.small s

theorem exceptions (s : ℕ) : (M^s)^2 * (card K * 2^L * card E)^s ≤ card C ^ s * T^s := by
  rw [pow_right_comm,← mul_pow,← mul_pow]
  exact Nat.pow_le_pow_left h.hits s

end JetRates

def WholeGoal : Prop := ∀ {K H E C : Type} [Fintype K] [Fintype H] [Fintype E] [Fintype C]
    [AddCommGroup K] [AddCommGroup H] [AddCommGroup E] [AddCommGroup C] [DecidableEq E] [DecidableEq C]
    {L cap B M T q r R b : ℕ} (w : Fin L → K × H) (S : Finset (Mask L)),
    JetRates K H E C L cap B M T q r R → ChartScheme w S cap B → Panel w E C cap B M T →
    32 * T ≤ b → JointOracle (K × H) E C b

end Boost.Joint
