/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.TranslateMath

noncomputable section
open scoped Classical
namespace Boost.Offset.Translate
open Finset Tensor

variable {A Z : Type} [Fintype A] [Fintype Z]

section
variable {m s : ℕ} (f : Fin m → Wrd Z s → Wrd A s)

def multiplicity (x : Wrd A s) : ℕ := ∑ r, ∑ z, if f r z = x then 1 else 0

omit [Fintype A] in
theorem mult_le (x : Wrd A s) : multiplicity f x ≤ m * Fintype.card Z ^ s := by
  calc
    _ ≤ ∑ _ : Fin m, ∑ _ : Wrd Z s, (1 : ℕ) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> simp
    _ = _ := by simp [Wrd]

theorem mult_live [DecidableEq A] : live (multiplicity f) =
    (univ.image (fun u : Fin m × Wrd Z s => f u.1 u.2)).card := by
  have mem (x : Wrd A s) : 0 < multiplicity f x ↔ x ∈
      univ.image (fun u : Fin m × Wrd Z s => f u.1 u.2) := by
    simp only [mem_image,mem_univ,true_and,Prod.exists]
    constructor
    · contrapose!
      intro h
      simp [multiplicity,h]
    · rintro ⟨r,z,rfl⟩
      exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨r,mem_univ _,
        sum_pos' (fun _ _ => Nat.zero_le _) ⟨z,mem_univ _,by simp⟩⟩
  simp only [live,mem, ← sum_filter]
  rw [sum_const, smul_eq_mul, mul_one]
  congr 1
  ext x
  simp

omit [Fintype A] in
theorem mult_scat (h : Wrd A s → ℤ) :
    scat f (fun r z => h (f r z)) = fun x => (multiplicity f x : ℤ) * h x := by
  funext x
  simp only [scat, multiplicity, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul]
  refine sum_congr rfl fun r _ => sum_congr rfl fun z _ => ?_
  split <;> simp_all

end

def tabN {s : ℕ} (f : Wrd A s → ℕ) := tabZ fun x => (f x : ℤ)

variable {I : Type} {n s m t : I → ℕ} {e : I → Val}
    {f g : ∀ i, Wrd A (s i) → ℕ} {key : ∀ i, Fin (m i) → Wrd Z (s i) → Wrd A (s i)}

theorem mult_ok (hs : Short n s) (fs : FastN n e s) (pm : Poly n m) (fm : FastN n e m)
    (fk : KeysOK n e key) (ha : ∀ i, Fintype.card A ^ s i ≤ t i)
    (hz : ∀ i, m i * Fintype.card Z ^ s i ≤ t i) :
    Can n e t (fun i => tabN (multiplicity (key i))) := by
  have h := scat_ok key (fun _ _ _ => 1) hs fs pm fm fk (by
    intro J p d r z he hr hf; exact Can.const 1)
  apply (h.mono (Within.add (.of_le hz) (.of_le ha))).congr
  intro i
  exact congrArg tabZ (funext fun x => by simp [scat,multiplicity])

theorem tabN_get {x : ∀ i, Wrd A (s i)} (hs : Short n s) (fs : FastN n e s)
    (hf : Fast n e (fun i => tabN (f i))) (hx : FastV n e x) : FastN n e (fun i => f i (x i)) :=
  tabZ_get (f := fun i y => (f i y : ℤ)) hs fs hf hx

theorem tabN_index (hs : Short n s) (hf : Fast n e (fun i => tabN (f i))) :
    FastN (n ∘ Sigma.fst) (ext e (fun i => Fintype.card A ^ s i))
      (fun j => f j.1 (Radix.all (s j.1) j.2)) := by
  let len (i : I) := Fintype.card A ^ s i
  exact Fast.get (e := ext e len) (n := n ∘ Sigma.fst) (len := len ∘ Sigma.fst)
    (f := fun j u => Val.nat (f j.1 (Radix.all (s j.1) u))) (Fast.extend hf len)
    (fun j => j.2) FastN.idx ((hs.pow (Fintype.card A)).comp Sigma.fst)

def Bdd (n : I → ℕ) (f : ∀ i, Wrd A (s i) → ℕ) : Prop := ∃ b, Poly n b ∧ ∀ i x, f i x ≤ b i

variable [AddCommGroup A]

set_option maxHeartbeats 600000 in
theorem shift_ok (hs : Short n s) (fs : FastN n e s)
    (hf : Fast n e (fun i => tabN (f i))) (hg : Fast n e (fun i => tabN (g i)))
    (pf : Bdd n f) (pg : Bdd n g) :
    Can n e (fun i => Fintype.card A ^ s i) (fun i => vec (shift (f i) (g i))) := by
  let len (i : I) := Fintype.card A ^ s i
  have pl := hs.pow (Fintype.card A)
  have fl := FastN.pow (FastN.const (Fintype.card A)) fs hs.slow
  obtain ⟨u,pu,hu⟩ := pf
  obtain ⟨v,pv,hv⟩ := pg
  have fx : FastN (n ∘ Sigma.fst) (ext e len) (fun j => keyX (f j.1) j.2) := by
    have h := (tabN_index (f := f) hs hf).eq (.const 0)
      ((pu.comp Sigma.fst).mono fun _ => hu _ _) (.const 0)
    exact h.iteN (.const 0) (.const 1)
  have fy : FastN (n ∘ Sigma.fst) (ext e len) (fun j => keyY (g j.1) j.2) := by
    have h := (FastN.const 0).lt (tabN_index (f := g) hs hg) (.const 0)
      ((pv.comp Sigma.fst).mono fun _ => hv _ _)
    exact h.iteN (.const 0) (.const 2)
  have fa : FastV (n ∘ Sigma.fst) (ext e len) (fun j => Radix.all (A := A) (s j.1) j.2) :=
    Radix.all_fast (hs.comp Sigma.fst) (Fast.extend fs len) (A := A) (k := fun j => j.2) FastN.idx
  have hm : MassOK n e (len+len) (fun i => gain (f i) (g i)) :=
    diff_ok (n := n) (e := e) (s := s) (a := len) (b := len) (A := A)
    (fun i => keyX (f i)) (fun i => keyY (g i))
    (fun i => Radix.all (A := A) (s i)) (fun i => Radix.all (A := A) (s i)) hs fs
    pl fl pl fl ((Poly.const 1).mono fun _ => by unfold keyX; split <;> decide) fx
    ((Poly.const 2).mono fun _ => by unfold keyY; split <;> decide) fy fa fa
  have pp : Poly n (fun i => ∑ z, gain (f i) (g i) z) :=
    (pl.mul pl).mono fun i => diff_sum_le (keyX (f i)) (keyY (g i))
      (Radix.all (A := A) _) (Radix.all (A := A) _)
  have H := pick_ok (b := len+len) true (fun i => gain (f i) (g i)) hs fs pp hm
  exact H.mono (Within.add (f := len) (g := len) (.of_le fun _ => le_rfl) (.of_le fun _ => le_rfl))

end Boost.Offset.Translate
