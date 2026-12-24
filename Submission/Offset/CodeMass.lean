/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.CodeMath
import Submission.Offset.Shift

noncomputable section
open scoped Classical
open Finset
namespace Boost.Offset.Code
open Tensor

variable {L : ℕ} (u : ℕ) (S : Finset (Mask L))

def letter (x : Mask L) (y : ↥S) (t k : ℕ) :=
  if t < k then miss u x y.val else ∑ z ∈ S, miss u x z

def rowMass {s : ℕ} (v : Wrd (Mask L) s) (y : Wrd ↥S s) (k : ℕ) :=
  ∏ t, letter u S (v t) (y t) t.val k

theorem cost_mass {m s : ℕ} (M : Fin m → Wrd (Mask L) s) (v : Wrd ↥S s) (k : ℕ) :
    mass (cost u S M) v k = ∑ i, rowMass u S (M i) v k := by
  let term (i : Fin m) (t : Fin s) (y : ↥S) :=
    if t.val < k → y = v t then miss u (M i t) y.val else 0
  have he (x : Wrd ↥S s) :
      (if ∀ t, t.val < k → x t = v t then cost u S M x else 0) =
        ∑ i, ∏ t, term i t (x t) := by
    split
    · next h =>
        refine sum_congr rfl fun i _ => prod_congr rfl fun t _ => ?_
        exact (if_pos (h t)).symm
    · next h =>
        push Not at h
        obtain ⟨t, ht, hn⟩ := h
        symm
        exact sum_eq_zero fun i _ => prod_eq_zero (mem_univ t) (by simp [term, ht, hn])
  unfold mass
  apply Eq.trans (b := ∑ x : Wrd ↥S s, ∑ i, ∏ t, term i t (x t))
  · refine sum_congr rfl fun x _ => ?_
    have hh := he x
    by_cases h : ∀ t, t.val < k → x t = v t
    · rw [if_pos h] at hh ⊢; exact hh
    · rw [if_neg h] at hh ⊢; exact hh
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fintype.prod_sum (term i)]
  refine prod_congr rfl fun t _ => ?_
  by_cases h : t.val < k
  · simp [letter, term, h]
  · simpa only [term, h, false_implies, if_true, letter, if_false] using
      sum_coe_sort S (miss u (M i t))

variable {I : Type} {n s m k : I → ℕ} {e : I → Val}

open Radix in
theorem prod_fast (f : ∀ i, Fin (s i) → ℕ) (ss : Slow n s) (fs : FastN n e s)
    (body : FastN (n ∘ Sigma.fst) (ext e s) (fun z => f z.1 z.2)) :
    FastN n e (fun i => ∏ t, f i t) := by
  let stage (i : I) (r : ℕ) := ∏ t ∈ initial (s i) r, f i t
  suffices h : FastN n e (fun i => stage i (s i)) by simpa only [stage, initial_full] using h
  refine Fast.iter (fun i t => .nat (stage i t)) fs ss ?_ ?_
  · simpa only [stage, initial_zero, prod_empty] using (FastN.const (n := n) (e := e) 1)
  · have he (z : Idx s) : stage z.1 (z.2.val + 1) = f z.1 z.2 * stage z.1 z.2.val := by
      simp only [stage, initial_succ, prod_insert (initial_notMem _)]
    simp_rw [he]
    exact FastN.mul (Fast.comp (Can.fst _ _) body) (Can.snd _ _)

theorem rowMass_fast {x : ∀ i, Wrd (Mask L) (s i)} {v : ∀ i, Wrd ↥S (s i)}
    (hs : Short n s) (fs : FastN n e s) (fx : FastV n e x) (fv : FastV n e v)
    (fk : FastN n e k) (hk : ∀ i, k i ≤ s i) :
    FastN n e (fun i => rowMass u S (x i) (v i) (k i)) := by
  apply prod_fast (fun i t => letter u S (x i t) (v i t) t.val (k i)) hs.slow fs
  have ht := FastN.lt (FastN.idx (e := e)) (Fast.extend fk s) hs.poly.index
    ((hs.poly.mono hk).comp Sigma.fst)
  have h1 := FastV.atIdx hs.poly fx
  have h2 := FastV.atIdx hs.poly fv
  exact ht.iteN ((h1.zip h2 Prod.mk).toNat (fun z => miss u z.1 z.2.val))
    (h1.toNat fun x => ∑ z ∈ S, miss u x z)

theorem cost_ok (M : ∀ i, Fin (m i) → Wrd (Mask L) (s i))
    (hs : Short n s) (fs : FastN n e s) (pm : Poly n m) (fm : FastN n e m)
    (hM : Fast n e (fun i => .tab fun r => vec (M i r))) :
    MassOK n e m (fun i => cost u S (M i)) := by
  intro J p d v k he fv fk hk
  let weight (j : J) (r : Fin (m (p j))) := rowMass u S (M (p j) r) (v j) (k j)
  have hbody : FastN (n ∘ p ∘ Sigma.fst) (ext d (m ∘ p)) (fun z => weight z.1 z.2) := by
    have hx : FastV (n ∘ p ∘ Sigma.fst) (ext d (m ∘ p))
        (fun z => M (p z.1) z.2) :=
      Fast.get (I := Idx (m ∘ p)) (len := m ∘ p ∘ Sigma.fst) (f := fun z r => vec (M (p z.1) r))
        (Fast.extend (pullFast p he hM) (m ∘ p)) (fun z => z.2) FastN.idx (pm.comp _)
    exact rowMass_fast u S (hs.comp (p ∘ Sigma.fst)) (Fast.extend (pullFast p he fs) _)
      hx (Fast.extend fv _) (Fast.extend fk _) (fun z => hk z.1)
  apply (Can.sum (pm.comp p) (pullFast p he fm) (fun j r => (weight j r : ℤ)) hbody.cast).congr
  intro j
  simp [Val.nat, cost_mass, weight]

theorem cost_poly (M : ∀ i, Fin (m i) → Wrd (Mask L) (s i)) (hs : Short n s) (pm : Poly n m) :
    Poly n (fun i => ∑ x, cost u S (M i) x) := by
  apply (pm.mul (hs.pow (S.card * 2 ^ L))).mono
  intro i
  apply cost_total
  intro r t
  simpa only [smul_eq_mul] using sum_le_card_nsmul S (miss u (M i r t)) (2 ^ L)
    (fun _ _ => Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))

theorem nextWord_ok (hne : S.Nonempty) (M : ∀ i, Fin (m i) → Wrd (Mask L) (s i))
    (hs : Short n s) (fs : FastN n e s) (pm : Poly n m) (fm : FastN n e m)
    (hM : Fast n e (fun i => .tab fun r => vec (M i r))) :
    Can n e m (fun i => vec (nextWord u S hne (M i))) := by
  let _ := hne.to_subtype
  have hp := pick_ok false (fun i => cost u S (M i)) hs fs (cost_poly u S M hs pm)
    (cost_ok u S M hs fs pm fm hM)
  apply Search.post (Search.join (Fast.any Can.id m) hp)
  exact FastV.map hs (Fast.comp (Can.fst _ _) fs) (Can.snd _ _) Subtype.val

end Boost.Offset.Code
