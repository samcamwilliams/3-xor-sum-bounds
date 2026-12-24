/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.TranslateGrid

noncomputable section
open scoped Classical
namespace Boost.Offset.Translate
open Tensor

variable {A Z : Type} [Fintype A] [Fintype Z] [AddCommGroup A]

def state {s : ℕ} (f : Wrd A s → ℕ) (v : Wrd A s → ℤ) :=
  Val.pair (tabN f) (tabZ fun x => (f x : ℤ) * v x)

def TranslatesOK {I : Type} (n : I → ℕ) (e : I → Val) (t : I → ℕ) {m s : I → ℕ}
    (key : ∀ i, Fin (m i) → Wrd Z (s i) → Wrd A (s i))
    (v : ∀ i, Wrd A (s i) → ℤ) : Prop :=
  ∀ ⦃J : Type⦄ (p : J → I) {d : J → Val} (a : ∀ j, Wrd A (s (p j))),
    Fast (n ∘ p) d (e ∘ p) → FastV (n ∘ p) d a →
    ∃ out, Can (n ∘ p) d (t ∘ p) out ∧
      AnswersOK (n ∘ p) out (fun j r z => v (p j) (key (p j) r z + a j))

variable {I J : Type} {n s m t : I → ℕ} {e : I → Val} {d : J → Val}
  {key : ∀ i, Fin (m i) → Wrd Z (s i) → Wrd A (s i)}
  {v : ∀ i, Wrd A (s i) → ℤ} {a : ∀ i, Wrd A (s i)}
  {f g : ∀ i, Wrd A (s i) → ℕ}

theorem TranslatesOK.pull (h : TranslatesOK n e t key v) (p : J → I) (he : Fast (n ∘ p) d (e ∘ p)) :
    TranslatesOK (n ∘ p) d (t ∘ p) (fun j => key (p j)) (fun j => v (p j)) := by
  intro R q env a hd
  exact h (p ∘ q) a (pullFast q hd he)

omit [AddCommGroup A] in
theorem keys_pull (h : KeysOK n e key) (p : J → I) (he : Fast (n ∘ p) d (e ∘ p)) :
    KeysOK (n ∘ p) d (fun j => key (p j)) := by
  intro R q env r z hd
  exact h (p ∘ q) r z (pullFast q hd he)

omit [AddCommGroup A] in
theorem init_ok (hs : Short n s) (fs : FastN n e s) :
    Can n e (fun i => Fintype.card A ^ s i) (fun i => state 0 (v i)) := by
  have h := tabZ_ok (A := A) (fun _ _ => 0) hs fs (by intro; intros; exact Can.const 0)
  apply (parallel h h).congr
  intro i
  simp [state,tabN]

theorem tab_step (hs : Short n s) (fs : FastN n e s)
    (hf : Fast n e (fun i => state (f i) (v i))) (hg : Fast n e (fun i => tabN (g i)))
    (fa : FastV n e a)
    (hv : Fast n e (fun i => tabZ fun y => (g i y : ℤ) * v i (y + a i))) :
    Can n e (fun i => Fintype.card A ^ s i) (fun i => state (update (f i) (g i) (a i)) (v i)) := by
  apply parallel
  · apply tabZ_ok _ hs fs
    intro R p env x he hx
    have ff := pullFast p he fs
    have fy := FastV.sub (hs.comp p) ff hx (y := fun j => a (p j)) (pullFast p he fa)
    have fx := tabN_get (f := fun j => f (p j)) (hs.comp p) ff (pullFast p he hf.fst) hx
    have gy := tabN_get (f := fun j => g (p j)) (hs.comp p) ff (pullFast p he hg) fy
    exact (fx.add gy).cast
  · apply tabZ_ok _ hs fs
    intro R p env x he hx
    have ff := pullFast p he fs
    have fy := FastV.sub (hs.comp p) ff hx (y := fun j => a (p j)) (pullFast p he fa)
    have fx := tabZ_get (f := fun j y => (f (p j) y : ℤ)*v (p j) y)
      (hs.comp p) ff (pullFast p he hf.snd) hx
    have gy := tabZ_get (f := fun j y => (g (p j) y : ℤ)*v (p j) (y + a (p j)))
      (hs.comp p) ff (pullFast p he hv) fy
    apply (fx.add gy).congr
    intro j
    simp [update,add_mul]

theorem response (hs : Short n s) (fs : FastN n e s) (pm : Poly n m) (fm : FastN n e m)
    (ha : ∀ i, Fintype.card A ^ s i ≤ t i) (hz : ∀ i, m i * Fintype.card Z ^ s i ≤ t i)
    (hk : KeysOK n e key) (h : TranslatesOK n e t key v) (fa : FastV n e a) :
    Can n e t (fun i => tabZ fun y => (multiplicity (key i) y : ℤ) * v i (y + a i)) := by
  obtain ⟨out,ho,hv⟩ := h id a Can.id fa
  let env (i : I) := Val.pair (e i) (out i)
  have he : Fast n env e := Can.fst _ _
  apply serial (keep ho)
  have ans : AnswersOK n env (fun i r z => v i (key i r z + a i)) :=
    hv.pull id (Can.snd _ _)
  apply ((scat_ok key (fun i r z => v i (key i r z + a i)) hs (Fast.comp he fs)
      pm (Fast.comp he fm) (keys_pull hk id he) ans).mono (Within.add (.of_le hz) (.of_le ha))).congr
  intro i
  exact congrArg tabZ (mult_scat (key i) (fun y => v i (y+a i)))

theorem step (hs : Short n s) (fs : FastN n e s) (pm : Poly n m) (fm : FastN n e m)
    (ha : ∀ i, Fintype.card A ^ s i ≤ t i) (hz : ∀ i, m i * Fintype.card Z ^ s i ≤ t i)
    (hk : KeysOK n e key) (h : TranslatesOK n e t key v)
    (hf : Fast n e (fun i => state (f i) (v i)))
    (hg : Fast n e (fun i => tabN (multiplicity (key i)))) (pf : Bdd n f) :
    Can n e t (fun i => state (update (f i) (multiplicity (key i))
      (shift (f i) (multiplicity (key i)))) (v i)) := by
  let g (i : I) := multiplicity (key i)
  have pg : Bdd n g := ⟨_, pm.mul (hs.pow (Fintype.card Z)),fun i => mult_le (key i)⟩
  let a (i : I) := shift (f i) (g i)
  have sc : Can n e t (fun i => vec (a i)) := (shift_ok hs fs hf.fst hg pf pg).le ha
  let env (i : I) := Val.pair (e i) (vec (a i))
  have he : Fast n env e := Can.fst _ _
  have fa : FastV n env a := Can.snd _ _
  have ans := response hs (Fast.comp he fs) pm (Fast.comp he fm) ha hz
    (keys_pull hk id he) (h.pull id he) fa
  apply serial (keep sc)
  apply serial (keep ans)
  exact (tab_step (f := f) (v := v) (a := a) (g := g) hs
    (Fast.comp (Can.fst _ _) (Fast.comp he fs))
    (Fast.comp (Can.fst _ _) (Fast.comp he hf)) (Fast.comp (Can.fst _ _) (Fast.comp he hg))
    (Fast.comp (Can.fst _ _) fa) (Can.snd _ _)).le ha

end Boost.Offset.Translate
