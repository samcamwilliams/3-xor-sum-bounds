/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Plans

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell
open Joint Offset Tensor

variable {I G E C : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup C]
  [Fintype G] [Fintype E] [Fintype C] {f d h t o J b k r : ℕ}
  {n s len : I → ℕ} {e : I → Val}

private def admissible (b : ℕ) {m : ℕ} (a : Wrd (Fin (J+1)) m) : Wrd (Fin (J+1)) m :=
  if degree a ≤ (b+1)*m then a else fun _ => Fin.last J

private theorem admissible_fast (b : ℕ) (hs : Short n s) (fs : FastN n e s)
    {a : ∀ i, Wrd (Fin (J+1)) (s i)} (ha : FastV n e a) :
    FastV n e (fun i => admissible b (a i)) := by
  have pd : Poly n (fun i => degree (a i)) := by
    refine (hs.poly.mul (.const J)).mono fun i => ?_
    simpa [degree] using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => Nat.sub_le J (a i j).val))
  have test := (fast_degree hs fs ha).le ((FastN.const (b+1)).mul fs) pd (hs.mul (b+1)).poly
  apply (test.ite ha (FastV.const hs fs (Fin.last J))).congr
  intro i
  by_cases hi : degree (a i) ≤ (b+1)*s i <;> simp [admissible, hi]

private theorem weighted_admissible {m : ℕ} (hb : b ≤ J) (a : Wrd (Fin (J+1)) m)
    (q : Wrd (Fin (J+1)) m → ℤ) :
    coef (b*m) a * q (admissible b a) = coef (b*m) a * q a := by
  by_cases hz : coef (b*m) a = 0
  · simp [hz]
  have ha : degree a ≤ (b+1)*m := by
    rw [Nat.add_mul, Nat.one_mul]
    exact (coef_support (by rw [Nat.mul_comm m J]; exact Nat.mul_le_mul_right _ hb) hz).2
  rw [admissible, if_pos ha]

omit [AddCommGroup G] [AddCommGroup E] in
private theorem weightedTable (hs : Short n s) (fs : FastN n e s)
    (pl : Poly n len) (fl : FastN n e len) (hl : ∀ i, 0 < len i)
    (w : Idx len → ℤ) (fw : FastZ (n ∘ Sigma.fst) (ext e len) w)
    (data : Idx len → Val) (q : ∀ z : Idx len, Trip G E (s z.1) → ℤ)
    (hq : Read (n ∘ Sigma.fst) (s ∘ Sigma.fst) data q) :
    Can n (fun i => (e i).pair (.tab fun j => data ⟨i,j⟩))
      (fun i => card (Point G E) ^ s i * len i)
      (fun i => tabZ (fun u => ∑ j, w ⟨i,j⟩ * q ⟨i,j⟩ u)) := by
  let env i := (e i).pair (.tab fun j => data ⟨i,j⟩)
  let count i := card (Point G E) ^ s i
  let x (z : Idx count) := Radix.all (A := Point G E) (s z.1) z.2
  have fs' : FastN n env s := Fast.comp (Can.fst _ _) fs
  have fx : FastV (n ∘ Sigma.fst) (ext env count) x :=
    Radix.all_fast (hs.comp Sigma.fst) (Fast.extend fs' count) FastN.idx
  refine Can.tabBound (b := len) (hs.pow (card (Point G E)))
    (FastN.pow (.const _) fs' hs.slow)
    (fun i a => .num (∑ j, w ⟨i,j⟩ * q ⟨i,j⟩ (x ⟨i,a⟩))) hl ?_
  refine Can.sum (pl.comp Sigma.fst) (Fast.extend (Fast.comp (Can.fst _ _) fl) count)
    (fun z j => w ⟨z.1,j⟩ * q ⟨z.1,j⟩ (x z)) ?_
  let m : Idx count → ℕ := len ∘ Sigma.fst
  let p (z : Idx m) : Idx len := ⟨z.1.1,z.2⟩
  have base : Fast (n ∘ Sigma.fst ∘ Sigma.fst) (ext (ext env count) m)
      (fun z => env z.1.1) := Fast.fst (Can.fst ..)
  have idx := FastN.idx (n := n ∘ Sigma.fst) (e := ext env count) (len := m)
  have back : Fast (n ∘ Sigma.fst ∘ Sigma.fst) (ext (ext env count) m)
      (ext e len ∘ p) := Fast.pair (Fast.fst base) idx
  have fd : Fast (n ∘ Sigma.fst ∘ Sigma.fst) (ext (ext env count) m) (data ∘ p) :=
    Fast.get (len := len ∘ Sigma.fst ∘ Sigma.fst) (f := fun z j => data ⟨z.1.1,j⟩)
      (Fast.snd base) (fun z => z.2) idx ((pl.comp Sigma.fst).comp Sigma.fst)
  exact FastZ.mul (pullFast p back fw) (hq p (fun z => x z.1) fd (Fast.extend fx m))

theorem many {B : Board G E f d h t o} {L : Flag h J}
    (hb : b ≤ J) (hr : card (Point G E)^k ≤ r) (one : Single B L b k r C) :
    Many B L b k r C := by
  intro I n s e D S hs fs hj hS hw
  let m i := k*s i
  have hm : Short n m := hs.mul k
  have fm : FastN n e m := (FastN.const k).mul fs
  let len i := card (Fin (J+1)) ^ m i
  have pl : Poly n len := hm.pow _
  have fl : FastN n e len := (FastN.const _).pow fm hm.slow
  have hl (i) : 0 < len i := pow_pos Fintype.card_pos _
  let p := (Sigma.fst : Idx len → I)
  let a (z : Idx len) := Radix.all (A := Fin (J+1)) (m z.1) z.2
  have he : Fast (n ∘ p) (ext e len) (e ∘ p) := Can.fst _ _
  have fa : FastV (n ∘ p) (ext e len) a :=
    Radix.all_fast (hm.comp p) (Fast.extend fm len) FastN.idx
  have bound (z : Idx len) : degree (admissible b (a z)) ≤ (b+1)*m (p z) := by
    unfold admissible
    split
    · assumption
    · simp [degree]
  have shift : ShiftOK (n ∘ p) (m ∘ p) (ext e len) (fun z => S (p z)) := by
    intro Y u env x hu hx
    exact hS (p ∘ u) x (pullFast u hu he) hx
  obtain ⟨data, cost, read⟩ := one (fun z => D (p z)) (fun z => S (p z))
    (fun z => admissible b (a z)) (hs.comp p) (Fast.extend fs len) (hj.pull p he) shift
    (admissible_fast b (hm.comp p) (Fast.extend fm len) fa) bound
  let time i := ((J+1)^k*r)^s i
  have rp : 0 < r := (pow_pos Fintype.card_pos k).trans_le hr
  let env i := (e i).pair (.tab fun j => data ⟨i,j⟩)
  have prep : Can n e time env := keep ((Can.tabBound (b := fun i => r ^ s i) pl fl
    (fun i j => data ⟨i,j⟩) (fun _ => pow_pos rp _) cost).le fun i => by
      simp only [time, len, m, Fintype.card_fin, mul_pow, pow_mul, le_refl])
  let ans i := full B (D i) (S i) L b
  have table : Can n env time (fun i => tabZ (ans i)) := by
    have run := weightedTable hm fm pl fl hl (fun z => coef (b*m (p z)) (a z))
      (hw.coef p a he fa) data (fun z => box B (D (p z)) (S (p z)) L (admissible b (a z))) read
    apply (run.le (s := time) ?_).congr
    · intro i
      apply congrArg tabZ
      funext u
      unfold ans full
      rw [← Equiv.sum_comp (Radix.all (m i))]
      apply Finset.sum_congr rfl
      intro j _
      exact weighted_admissible hb (a ⟨i,j⟩) (fun v => box B (D i) (S i) L v u)
    · intro i
      simp only [time, len, m, Fintype.card_fin, mul_pow, pow_mul]
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)
  refine ⟨_, keep (serial prep table), ?_⟩
  intro Y u env' x hu hx
  exact tabZ_get (f := fun j => ans (u j)) (hm.comp u)
    (pullFast u (Fast.fst hu) fm) (Fast.snd hu) hx

end Boost.Shell
