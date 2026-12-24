/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.TranslateStep

noncomputable section
open scoped Classical
namespace Boost.Offset.Translate
open Tensor

variable {A Z I : Type} [Fintype A] [Fintype Z] [AddCommGroup A]
  {n s m t len b : I → ℕ} {e : I → Val}
  {key : ∀ i, Fin (m i) → Wrd Z (s i) → Wrd A (s i)}
  {v : ∀ i, Wrd A (s i) → ℤ}

theorem iterate (hs : Short n s) (fs : FastN n e s) (pm : Poly n m) (fm : FastN n e m)
    (ha : ∀ i, Fintype.card A ^ s i ≤ t i) (hz : ∀ i, m i * Fintype.card Z ^ s i ≤ t i)
    (hk : KeysOK n e key) (h : TranslatesOK n e t key v)
    (pl : Poly n len) (fl : FastN n e len)
    (hi : Fast n e (fun i => state 0 (v i)))
    (hg : Fast n e (fun i => tabN (multiplicity (key i)))) :
    Can n e (fun i => len i * t i)
      (fun i => state (visit (multiplicity (key i)) (len i)) (v i)) := by
  let F (i : I) (k : ℕ) := visit (multiplicity (key i)) k
  let st (i : I) (k : ℕ) := state (F i k) (v i)
  let env (j : Idx len) := Val.pair (ext e len j) (st j.1 j.2.val)
  apply Can.iterBound pl fl st hi (fun i => (pow_pos Fintype.card_pos _).trans_le (ha i))
  have he : Fast (n ∘ Sigma.fst) env (e ∘ Sigma.fst) := Fast.fst (Can.fst _ _)
  have pf : Bdd (n ∘ Sigma.fst) (fun j : Idx len => F j.1 j.2.val) :=
    ⟨_,pl.index.mul ((pm.mul (hs.pow (Fintype.card Z))).comp Sigma.fst),
      fun j => visit_le (mult_le (key j.1)) j.2.val⟩
  have hf : Fast (n ∘ Sigma.fst) env (fun j => state (F j.1 j.2.val) (v j.1)) := Can.snd _ _
  have hstep := step (t := t ∘ Sigma.fst) (hs.comp Sigma.fst) (pullFast Sigma.fst he fs)
    (pm.comp Sigma.fst) (pullFast Sigma.fst he fm) (fun j => ha j.1) (fun j => hz j.1)
    (keys_pull hk Sigma.fst he) (h.pull Sigma.fst he) hf (pullFast Sigma.fst he hg) pf
  apply hstep.congr
  intro j
  simp only [st,F,visit]

omit [AddCommGroup A] in
theorem read_state {f : ∀ i, Wrd A (s i) → ℕ} (hs : Short n s) (fs : FastN n e s)
    (ht : Fast n e (fun i => state (f i) (v i))) (pf : Bdd n f)
    (pv : ∃ u, Poly n u ∧ ∀ i x, (v i x).natAbs ≤ u i)
    (hf : ∀ i x, 0 < f i x) :
    Can n e (fun i => Fintype.card A ^ s i) (fun i => tabZ (v i)) := by
  apply tabZ_ok _ hs fs
  intro J p env x he hx
  have ff := pullFast p he fs
  have den := (tabN_get (f := fun j => f (p j)) (hs.comp p) ff (pullFast p he ht.fst) hx).cast
  have num := tabZ_get (f := fun j y => (f (p j) y : ℤ) * v (p j) y)
    (hs.comp p) ff (pullFast p he ht.snd) hx
  obtain ⟨u,pu,hu⟩ := pf
  obtain ⟨w,pw,hw⟩ := pv
  have pd : Poly (n ∘ p) (fun j => ((f (p j) (x j) : ℤ)).natAbs) := by
    simp only [Int.natAbs_natCast]
    exact (pu.comp p).mono fun _ => hu _ _
  have pn : Poly (n ∘ p) (fun j => (v (p j) (x j)).natAbs) := (pw.comp p).mono fun _ => hw _ _
  apply (num.div den (by simpa only [Int.natAbs_mul] using pd.mul pn) pd).congr
  intro j
  simp [(hf _ _).ne']

theorem all_ok [DecidableEq A] (hs : Short n s) (fs : FastN n e s) (pm : Poly n m) (fm : FastN n e m)
    (pb : Poly n b) (fb : FastN n e b) (bp : ∀ i, 0 < b i)
    (ha : ∀ i, Fintype.card A ^ s i ≤ t i) (hz : ∀ i, m i * Fintype.card Z ^ s i ≤ t i)
    (hk : KeysOK n e key) (h : TranslatesOK n e t key v)
    (pv : ∃ u, Poly n u ∧ ∀ i x, (v i x).natAbs ≤ u i)
    (hd : ∀ i, Fintype.card A ^ s i ≤ b i *
      (Finset.univ.image (fun u : Fin (m i) × Wrd Z (s i) => key i u.1 u.2)).card) :
    Can n e (fun i => b i * t i) (fun i => tabZ (v i)) := by
  let len (i : I) := rounds A (s i) (b i)
  have su := (hs.mul (Fintype.card A)).slow.add (.const 1)
  have pl : Poly n len := su.poly.mul pb
  have fl : FastN n e len := (((FastN.const _).mul fs).add (.const 1)).mul fb
  let g (i : I) := multiplicity (key i)
  let f (i : I) := visit (g i) (len i)
  let env (i : I) := Val.pair (e i) (.pair (state 0 (v i)) (tabN (g i)))
  have init : Can n e t env :=
    keep (parallel ((init_ok (v := v) hs fs).le ha) (mult_ok hs fs pm fm hk ha hz))
  have he : Fast n env e := Can.fst _ _
  have loop : Can n env (fun i => b i * t i) (fun i => state (f i) (v i)) := by
    have hloop := iterate (key := key) (v := v) hs (he.comp fs) pm (he.comp fm) ha hz
      (keys_pull hk id he) (h.pull id he) pl (he.comp fl)
      (Fast.fst (Can.snd _ _)) (Fast.snd (Can.snd _ _))
    apply hloop.mono
    simp only [len,rounds,mul_assoc]
    exact Within.mul su
  have ht (i : I) := Nat.le_mul_of_pos_left (t i) (bp i)
  have pf : Bdd n f := ⟨_, pl.mul (pm.mul (hs.pow (Fintype.card Z))),
    fun i => visit_le (mult_le (key i)) (len i)⟩
  have hp (i : I) (x : Wrd A (s i)) : 0 < f i x := by
    apply cover (b := b i)
    rw [mult_live]
    exact hd i
  apply serial (init.le ht)
  apply serial (keep loop)
  exact (read_state (v := v) (f := f) hs (Fast.comp (Can.fst _ _) (he.comp fs))
    (Can.snd _ _) pf pv hp).le fun i => (ha i).trans (ht i)

end Boost.Offset.Translate
