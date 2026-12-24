/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Paint.Cost

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Paint
open Joint Offset Tensor Shell Turn Pocket Strip
open Mid (Bits)

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

structure Album (O : Type) {f d h : ℕ} (P : Rotor f d h) where
  rep : O → Body f d
  path : Body f d → O × Septs h
  get : ∀ w, P.run (path w).2 (rep (path w).1) = w

variable {G E C I O : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup C]
  [Fintype G] [Fintype E] [Fintype C] [AddCommGroup O] [Fintype O]
  {p a l f d h t o J b s j : ℕ} [Fact p.Prime]
  (B : Board G (E × Vec p l) f d h t o) (K : G × E × Vec p l → RBits f d)
  (L : Flag h J) (b : ℕ) (A : (G × E) ≃+ Vec p a)
  (D : Jobs G E (Vec p l × C) s) (M : Rows p j (a*s+1))

def Album.load {P : Rotor f d h} (F : Album O P) (z : O × Septs h) := P.run z.2 (F.rep z.1)

def label (x : Wrd (O × Septs h) s) : ℤ := if fst x = 0 ∧ live L b (-snd x) then 1 else 0

variable [Roster B]

def mass (w : Wrd (Body f d) s) : ℤ :=
  if passes B w then fee A D M (arrival B w) (B.K ∘ w) else 0

def accept (r : Wrd (G × E × Vec p l) s) := push M (addr A (site r)) = front j (Packing.unpack (req D r))

variable (F : Album O B.rotor)

def roll (x : Wrd (O × Septs h) s) := mass B A D M (F.load ∘ x)

theorem mass_le (w : Wrd (Body f d) s) : (mass B A D M w).natAbs ≤ (card E)^s := by
  unfold mass
  split
  swap; · simp
  rw [Int.natAbs_natCast]
  refine (Finset.sum_le_sum (g := fun _ : Wrd E s => 1) ?_).trans ?_
  · intro _ _; split <;> omega
  · simp [Wrd]

theorem mix_load (w : Wrd (Body f d) s) :
    mix (label L b) (roll B A D M F) (F.path ∘ w) =
      ∑ x : Off L b s, mass B A D M (fun i => B.rotor.run (x.val i) (w i)) := by
  let toKey (x : Off L b s) : Wrd (O × Septs h) s := join 0 (-x.val)
  have inj : Function.Injective toKey := fun x y eq => Subtype.ext (neg_injective (congrArg snd eq))
  symm
  apply Fintype.sum_of_injective toKey inj
  · intro z hz
    have he : ¬ (fst z = 0 ∧ live L b (-snd z)) := by
      rintro ⟨h₀,h₁⟩
      apply hz
      refine ⟨⟨-snd z,h₁⟩,?_⟩
      change join (0 : Wrd O s) (- -snd z) = z
      rw [neg_neg,←h₀]; rfl
    simp [label,he]
  · intro x
    have hl : label L b (toKey x) = 1 := by
      unfold label
      exact if_pos ⟨rfl,by change live L b (- -x.val); rw [neg_neg]; exact x.property⟩
    rw [hl,one_mul,roll]
    apply congrArg (mass B A D M)
    funext i
    change B.rotor.run (x.val i) (w i) = B.rotor.run ((F.path (w i)).2 - -x.val i)
      (F.rep ((F.path (w i)).1 - 0))
    rw [sub_zero,sub_neg_eq_add,add_comm,B.rotor.add,F.get]

def incoming (w : Wrd (Body f d) s) : ℤ :=
  if (∀ i, okRow B K (w i).1) ∧ accept A D M (arrival B w) then
    mix (label L b) (roll B A D M F) (F.path ∘ w) else 0

theorem total_pairs : ∑ w, incoming B K L b A D M F w = ((contest B K L b A D).pairs M : ℤ) := by
  rw [Contest.pairs,Fintype.card_subtype,← Finset.sum_boole]
  let value (x : Tests B K L b s) : ℤ := if passes B (after B K x) then
    if accept A D M (arrival B x.2.1.val) ∧ push M (addr A (site (arrival B (after B K x)))) =
      front j (Packing.unpack (bill D B (after B K x) x.2.2)) then 1 else 0 else 0
  trans ∑ x, value x
  swap
  · symm
    apply Fintype.sum_of_injective (Subtype.val : Trials B K L b s → Tests B K L b s) Subtype.val_injective
    · intro x hx
      exact if_neg (fun he => hx ⟨⟨x,he⟩,rfl⟩)
    · intro x
      unfold value
      rw [if_pos x.property]
      exact if_congr Iff.rfl rfl rfl
  unfold value
  simp only [Tests,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  symm
  apply Fintype.sum_of_injective (Subtype.val : Faces B K s → Wrd (Body f d) s) Subtype.val_injective
  · intro w hw
    exact if_neg (fun he => hw ⟨⟨w,he.1⟩,rfl⟩)
  · intro w
    rw [incoming,mix_load]
    simp only [w.property,implies_true,true_and]
    by_cases hr : accept A D M (arrival B w.val)
    · simp only [hr,true_and]
      apply Finset.sum_congr rfl
      intro x _
      simp only [mass,fee,bill,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
      rw [Finset.ite_sum_zero]
      rfl
    · simp [hr]

end Boost.Paint
