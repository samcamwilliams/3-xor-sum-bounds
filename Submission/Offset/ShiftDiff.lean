/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.Shift
import Submission.Offset.Words

noncomputable section
open scoped Classical
namespace Boost.Offset
open Tensor

variable {A : Type} [Fintype A] [AddCommGroup A]

section Math

variable {a b s : ℕ} (X : Fin a → ℕ) (Y : Fin b → ℕ)
    (l : Fin a → Fin s → A) (r : Fin b → Fin s → A)

private theorem mass_diff (w : Fin s → A) (k : ℕ) :
    mass (diff X Y l r) w k = ∑ u, ∑ v,
      if X u = Y v ∧ (∀ t, t.val < k → (l u - r v) t = w t) then 1 else 0 := by
  unfold mass diff
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_eq_single (l u - r v)]
  · by_cases h : X u = Y v <;> simp [h]
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

theorem diff_sum : (∑ z, diff X Y l r z) = ∑ u, ∑ v, if X u = Y v then 1 else 0 := by
  simpa [mass_zero] using mass_diff X Y l r 0 0

theorem diff_sum_le : (∑ z, diff X Y l r z) ≤ a * b := by
  rw [diff_sum]
  calc
    _ ≤ ∑ _ : Fin a, ∑ _ : Fin b, (1 : ℕ) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split <;> simp
    _ = _ := by simp

namespace Shift

def cut (k : ℕ) (x : Fin s → A) (t : Fin s) := if t.val < k then x t else 0

def key (k u : ℕ) (x : Fin s → A) := Radix.code (cut k x) + Fintype.card A ^ s * u

theorem key_eq (k u v : ℕ) (x y : Fin s → A) :
    key k u x = key k v y ↔ u = v ∧ ∀ t, t.val < k → x t = y t := by
  have lt (z : Fin s → A) : Radix.code (cut k z) < Fintype.card A ^ s :=
    ((Radix.all s).symm (cut k z)).isLt
  have pos : 0 < Fintype.card A ^ s := pow_pos Fintype.card_pos _
  constructor
  · intro h
    have hq := congrArg (· / Fintype.card A ^ s) h
    have hr := congrArg (· % Fintype.card A ^ s) h
    simp only [key, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt (lt _), zero_add] at hq
    simp only [key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt _),
      Radix.code_injective.eq_iff] at hr
    refine ⟨hq, fun t ht => ?_⟩
    simpa [cut, ht] using congrFun hr t
  · rintro ⟨rfl,h⟩
    have he : cut k x = cut k y := by
      funext t
      by_cases ht : t.val < k
      · simp [cut, ht, h t ht]
      · simp [cut, ht]
    rw [key, key, he]

theorem mass_key (w : Fin s → A) (k : ℕ) :
    mass (diff X Y l r) w k =
      ∑ u, ∑ v, if key k (X u) (l u) = key k (Y v) (w + r v) then 1 else 0 := by
  rw [mass_diff]
  simp only [key_eq, Pi.add_apply, Pi.sub_apply, sub_eq_iff_eq_add]

end Shift
end Math

variable {I : Type} {n s a b : I → ℕ} {e : I → Val}

namespace Shift

theorem key_ok {k u : I → ℕ} {x : ∀ i, Fin (s i) → A} (hs : Short n s) (fs : FastN n e s)
    (fk : FastN n e k) (hk : ∀ i, k i ≤ s i) (pu : Poly n u) (fu : FastN n e u) (fx : FastV n e x) :
    Poly n (fun i => key (k i) (u i) (x i)) ∧ FastN n e (fun i => key (k i) (u i) (x i)) := by
  have fc : FastV n e (fun i => cut (k i) (x i)) := by
    apply FastV.tab fs hs.slow
    have ht := FastN.lt FastN.idx (Fast.extend fk s) hs.poly.index ((hs.poly.mono hk).comp Sigma.fst)
    apply (ht.ite (FastV.atIdx hs.poly fx) (FastF.const (0 : A))).congr
    intro j
    by_cases h : j.2.val < k j.1 <;> simp [cut, h]
  exact ⟨(Radix.code_poly hs _).add ((hs.pow _).mul pu),
    (Radix.code_fast hs fs fc).add ((FastN.pow (.const _) fs hs.slow).mul fu)⟩

theorem count_ok (X : ∀ i, Fin (a i) → ℕ) (Y : ∀ i, Fin (b i) → ℕ)
    (pa : Poly n a) (fa : FastN n e a) (pb : Poly n b) (fb : FastN n e b)
    (px : Poly (n ∘ Sigma.fst) (fun j : Idx a => X j.1 j.2))
    (fx : FastN (n ∘ Sigma.fst) (ext e a) (fun j => X j.1 j.2))
    (py : Poly (n ∘ Sigma.fst) (fun j : Idx b => Y j.1 j.2))
    (fy : FastN (n ∘ Sigma.fst) (ext e b) (fun j => Y j.1 j.2)) :
    Can n e (fun i => a i + b i) (fun i => .nat (∑ u, ∑ v, if X i u = Y i v then 1 else 0)) := by
  let hist (i : I) := Val.hist (X i) (fun _ => 1)
  have hh : Can n e a hist := Can.histFast pa fa X (fun _ _ => 1) px (Fast.pair fx (Can.const 1))
  let env (i : I) := Val.pair (e i) (hist i)
  have he : Fast (n ∘ Sigma.fst) (ext env b) (ext e b) :=
    Fast.pair (Fast.extend (Can.fst _ _) b) FastN.idx
  let wt (i : I) (v : Fin (b i)) : ℤ := ∑ u, if X i u = Y i v then 1 else 0
  have fw : FastZ (n ∘ Sigma.fst) (ext env b) (fun j => wt j.1 j.2) :=
    Fast.read (arr := fun j q => .num (∑ u, if X j.1 u = q then 1 else 0))
      (Fast.extend (Can.snd _ _) b) (Fast.comp he fy) py
  apply ((keep hh).comp (Can.sum pb (Fast.comp (Can.fst _ _) fb) wt fw)).congr
  intro i
  unfold wt Val.nat
  rw [Finset.sum_comm]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

end Shift

open Shift in
theorem diff_ok (X : ∀ i, Fin (a i) → ℕ) (Y : ∀ i, Fin (b i) → ℕ)
    (l : ∀ i, Fin (a i) → Fin (s i) → A) (r : ∀ i, Fin (b i) → Fin (s i) → A)
    (hs : Short n s) (fs : FastN n e s)
    (pa : Poly n a) (fa : FastN n e a) (pb : Poly n b) (fb : FastN n e b)
    (px : Poly (n ∘ Sigma.fst) (fun j : Idx a => X j.1 j.2))
    (fx : FastN (n ∘ Sigma.fst) (ext e a) (fun j => X j.1 j.2))
    (py : Poly (n ∘ Sigma.fst) (fun j : Idx b => Y j.1 j.2))
    (fy : FastN (n ∘ Sigma.fst) (ext e b) (fun j => Y j.1 j.2))
    (fl : FastV (n ∘ Sigma.fst) (ext e a) (fun j => l j.1 j.2))
    (fr : FastV (n ∘ Sigma.fst) (ext e b) (fun j => r j.1 j.2)) :
    MassOK n e (fun i => a i + b i) (fun i => diff (X i) (Y i) (l i) (r i)) := by
  intro J p d w k he fw fk hk
  let P (z : Idx (a ∘ p)) : Idx a := ⟨p z.1,z.2⟩
  let Q (z : Idx (b ∘ p)) : Idx b := ⟨p z.1,z.2⟩
  have ep : Fast ((n ∘ p) ∘ Sigma.fst) (ext d (a ∘ p)) (ext e a ∘ P) :=
    Fast.pair (Fast.extend he _) FastN.idx
  have eq' : Fast ((n ∘ p) ∘ Sigma.fst) (ext d (b ∘ p)) (ext e b ∘ Q) :=
    Fast.pair (Fast.extend he _) FastN.idx
  have fs' : FastN (n ∘ p) d (s ∘ p) := pullFast p he fs
  have hh := hs.comp p
  have fl' : FastV ((n ∘ p) ∘ Sigma.fst) (ext d (a ∘ p)) (fun z => l (p z.1) z.2) := pullFast P ep fl
  have fr' : FastV ((n ∘ p) ∘ Sigma.fst) (ext d (b ∘ p)) (fun z => r (p z.1) z.2) := pullFast Q eq' fr
  have fw' : FastV ((n ∘ p) ∘ Sigma.fst) (ext d (b ∘ p)) (fun z => w z.1) := Fast.extend fw _
  have left := key_ok (hh.comp Sigma.fst) (Fast.extend fs' _) (Fast.extend fk _) (fun z => hk z.1)
    (px.comp P) (pullFast P ep fx) fl'
  have right := key_ok (hh.comp Sigma.fst) (Fast.extend fs' _) (Fast.extend fk _) (fun z => hk z.1)
    (py.comp Q) (pullFast Q eq' fy) (FastV.add (hh.comp Sigma.fst) (Fast.extend fs' _) fw' fr')
  simp_rw [mass_key]
  exact Shift.count_ok (fun j u => key (k j) (X (p j) u) (l (p j) u))
    (fun j v => key (k j) (Y (p j) v) (w j + r (p j) v))
    (pa.comp p) (pullFast p he fa) (pb.comp p) (pullFast p he fb) left.1 left.2 right.1 right.2

end Boost.Offset
