/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.CorrectMath

noncomputable section
open scoped Classical
namespace Boost.Joint.Correct
open Offset Tensor
set_option synthInstance.maxSize 512

variable {K H I : Type} [Fintype K] [Fintype H] [AddCommGroup K] [AddCommGroup H]
    {L p r c : ℕ} [Fact p.Prime] {n m s time : I → ℕ} {e : I → Val}

def offVal {m : ℕ} (q : Off m) : Val := .pair (.nat q.val.1.val) (.nat q.val.2.val)

theorem off_ok (pm : Poly n m) (fm : FastN n e m) :
    Listed n e (fun i => m i ^ 2) (fun i => Off (m i)) (fun _ q => offVal q) := by
  let X i := Fin (m i) × Fin (m i)
  let f := fun i (q : X i) => Val.pair (.nat q.1.val) (.nat q.2.val)
  have base : Listed n e (fun i => m i ^ 2) X f := by
    have h := Listed.fin pm fm
    apply (h.prod h).mono
    exact Within.add (f := m) (g := fun i => sizeOfBag (fun i => Fin (m i)) i * m i)
      (.of_le fun _ => Nat.le_self_pow (by decide : 2 ≠ 0) _) (.of_le fun i => by simp [sizeOfBag,sq])
  apply base.filter (fun _ q => q.1 ≠ q.2)
  let v := (Sigma.fst : (Σ i, X i) → I)
  have fi : FastN (n ∘ v) (withRow e f) (fun q => q.2.1.val) := Fast.fst (Can.snd ..)
  have fj : FastN (n ∘ v) (withRow e f) (fun q => q.2.2.val) := Fast.snd (Can.snd ..)
  have eq := FastN.eq fi fj ((pm.comp v).mono fun q => q.2.1.isLt.le)
    ((pm.comp v).mono fun q => q.2.2.isLt.le)
  simpa only [Fin.val_inj,ne_eq] using FastP.not eq

variable (w : Fin L → K × H) (P : ∀ i, Plan (K × H) L (m i) (s i))
    (D : ∀ i, Jobs (K × H) (Vec p r) (Vec p c) (s i)) (a b : ∀ i, Wrd (K × H) (s i))
    (δ : ∀ i, Fin (m i) → Blocks p c (s i))

abbrev rows (i : I) := RowsAt w (P i) (D i) (a i) (b i) (δ i)

def enc (i : I) (x : rows w P D a b δ i) := Val.pair (offVal x.1) (payload x.2.val)

theorem aggregate (hs : Short n s) (fs : FastN n e s) (pm : Poly n m)
    (hp : PlanOK n e P) (hd : JobsOK n e D) (fa : FastV n e a) (fb : FastV n e b)
    (hl : Listed n e time (rows w P D a b δ) (enc w P D a b δ)) :
    ∃ out, Can n e time out ∧
      ResultOK n out (fun i t => correction w (P i) (D i t) (a i) (b i) (δ i)) := by
  let X := rows w P D a b δ
  let v := (Sigma.fst : (Σ i, X i) → I)
  let env := withRow e (enc w P D a b δ)
  let ix := fun q : Σ i, X i => q.2.1.val.1
  let jx := fun q : Σ i, X i => q.2.1.val.2
  let tok := fun q : Σ i, X i => q.2.2.val
  have he : Fast (n ∘ v) env (e ∘ v) := Can.fst ..
  have fi : FastN (n ∘ v) env (fun q => (ix q).val) := Fast.fst (Fast.fst (Can.snd ..))
  have fj : FastN (n ∘ v) env (fun q => (jx q).val) := Fast.snd (Fast.fst (Can.snd ..))
  have ftok : Fast (n ∘ v) env (fun q => payload (tok q)) := Fast.snd (Can.snd ..)
  have fz : FastV (n ∘ v) env (fun q => (tok q).1) := ftok.fst
  have fu : FastV (n ∘ v) env (fun q => (tok q).2.1) := ftok.snd.fst
  have ft : FastV (n ∘ v) env (fun q => (tok q).2.2) := ftok.snd.snd
  have hh := hs.comp v
  have ff := pullFast v he fs
  have hx := Except.left_fast w _ hh ff (pullFast v he fa) fz
  have hy := Except.right_fast w _ _ hh ff (hp.pull v he) (pullFast v he fb) jx fj fz
  have hj := hd.ok v _ he ft
  have fw := FastZ.mul (hj.wf id _ _ Can.id hx fu) (hj.wg id _ _ Can.id hy fu)
  have fk := Join.code_fast fi (Join.code_fast (Radix.code_fast hh ff fz) (Radix.code_fast hh ff ft))
  have pi : Poly (n ∘ v) (fun q => (ix q).val) := (pm.comp v).mono fun q => (ix q).isLt.le
  have pk := Join.code_poly pi (Join.code_poly (Radix.code_poly hh (fun q => (tok q).1))
    (Radix.code_poly hh (fun q => (tok q).2.2)))
  let keys := fun i => key w (P i) (D i) (a i) (b i) (δ i)
  let weights := fun i => weight w (P i) (D i) (a i) (b i) (δ i)
  have hc := hl.hist keys weights fk pk fw
  refine ⟨_,keep hc,?_⟩
  intro J u d t hout ht R y aux k z hae hk hz
  let q := u ∘ y
  have back := pullFast y hae hout
  have ss := hs.comp q
  have sf := pullFast q (Fast.fst back) fs
  have fk' := Join.code_fast hk (Join.code_fast (Radix.code_fast ss sf hz)
    (Radix.code_fast ss sf (x := fun j => t (y j)) (pullFast y hae ht)))
  have pi' : Poly (n ∘ q) (fun j => (k j).val) := (pm.comp q).mono fun j => (k j).isLt.le
  have pk' := Join.code_poly pi' (Join.code_poly (Radix.code_poly ss z)
    (Radix.code_poly ss (fun j => t (y j))))
  have fh : Fast (n ∘ q) aux (fun j => histogram (keys (q j)) (weights (q j))) := Fast.snd back
  apply (Fast.read fh fk' pk').congr
  intro j
  exact congrArg Val.num (total w (P (q j)) (D (q j)) (a (q j)) (b (q j)) (δ (q j)) (k j) (t (y j)) (z j))

end Boost.Joint.Correct
