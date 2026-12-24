/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.DenseMath
import Submission.Offset.Words
import Submission.Offset.KronBilin

noncomputable section
open scoped Classical
namespace Boost.Offset.Dense
open Tensor

variable {K H E C I : Type} [AddCommGroup K] [AddCommGroup H] [AddCommGroup C]
    [Fintype K] [Fintype H] [Fintype E] [Fintype C]
    {L : ℕ} (w : Fin L → K × H) {n s m : I → ℕ} {e : I → Val}
    {P : ∀ i, Plan (K × H) L (m i) (s i)} {D : ∀ i, Job (K × H) E C (s i)}
    {a b : ∀ i, Wrd (K × H) (s i)} {δ : ∀ i, Fin (m i) → Wrd C (s i)}

omit [AddCommGroup C] in
theorem first_ok (hs : Short n s) (fs : FastN n e s) (hD : JobOK n e D) (fa : FastV n e a) :
    Can n e (fun i => Fintype.card (X K H E C) ^ s i) (fun i => tabZ (first (D i) (a i))) := by
  apply tabZ_ok _ hs fs
  intro J p d x he hx
  have hs' := hs.comp p
  have fs' : FastN (n ∘ p) d (s ∘ p) := pullFast p he fs
  have ag : FastV (n ∘ p) d (fun j => a (p j)) := pullFast p he fa
  have fg := FastV.sub hs' fs' ag (FastV.map hs' fs' hx (fun t => t.1.1))
  have fu := FastV.map hs' fs' hx (fun t => t.1.2)
  have fc := FastV.map hs' fs' hx Prod.snd
  have ff : FastV (n ∘ p) d (fun j => (D (p j)).f (a (p j) - fun t => (x j t).1.1)
      (fun t => (x j t).1.2)) := hD.f p _ _ he fg fu
  exact (FastV.eq hs' fs' ff fc).iteZ (hD.wf p _ _ he fg fu) (FastZ.const 0)

theorem index_ok {A : Type} [Fintype A] (v : A → Cube L)
    (hs : Short n s) (fs : FastN n e s) (hP : PlanOK n e P) (fb : FastV n e b)
    {J : Type} (p : J → I) {d : J → Val} (r : ∀ j, Fin (m (p j))) (z : ∀ j, Wrd A (s (p j)))
    (he : Fast (n ∘ p) d (e ∘ p)) (hr : FastN (n ∘ p) d (fun j => (r j).val))
    (hz : FastV (n ∘ p) d z) :
    FastV (n ∘ p) d (fun j => b (p j) + (P (p j)).offsets (r j) +
      fun t => bits w (clip ((P (p j)).masks (r j) t) (v (z j t)))) := by
  have hs' := hs.comp p
  have fs' : FastN (n ∘ p) d (s ∘ p) := pullFast p he fs
  have fm : FastV (n ∘ p) d (fun j => (P (p j)).masks (r j)) := hP.masks p r he hr
  have fo : FastV (n ∘ p) d (fun j => (P (p j)).offsets (r j)) := hP.offsets p r he hr
  have fb' : FastV (n ∘ p) d (fun j => b (p j)) := pullFast p he fb
  exact FastV.add hs' fs' (FastV.add hs' fs' fb' fo)
    (FastV.zip hs' fs' fm hz (fun mask val => bits w (clip mask (v val))))

omit [AddCommGroup C] in
theorem weight_ok (hs : Short n s) (fs : FastN n e s) (hP : PlanOK n e P) (hD : JobOK n e D)
    (fb : FastV n e b) : AnswersOK n e (fun i => weight w (P i) (D i) (b i)) := by
  intro J p d r z he hr hz
  exact hD.wg p _ _ he (index_ok w Prod.fst hs fs hP fb p r z he hr hz)
    (FastV.map (hs.comp p) (pullFast p he fs) hz Prod.snd)

theorem key_ok (hs : Short n s) (fs : FastN n e s) (hP : PlanOK n e P) (hD : JobOK n e D)
    (fb : FastV n e b) (hd : ListOK n e (fun i j => vec (δ i j)))
    {J : Type} (p : J → I) {d : J → Val} (r : ∀ j, Fin (m (p j)))
    (z : ∀ j, Wrd (Cube L × E) (s (p j))) (he : Fast (n ∘ p) d (e ∘ p))
    (hr : FastN (n ∘ p) d (fun j => (r j).val)) (hz : FastV (n ∘ p) d z) :
    FastV (n ∘ p) d (fun j => key w (P (p j)) (D (p j)) (b (p j)) (δ (p j)) (r j) (z j)) := by
  have hs' := hs.comp p
  have fs' : FastN (n ∘ p) d (s ∘ p) := pullFast p he fs
  have fd : FastV (n ∘ p) d (fun j => δ (p j) (r j)) := hd p r he hr
  have fg : FastV (n ∘ p) d (fun j => (D (p j)).g (addr w (P (p j)) (b (p j)) (r j) (z j))
      (Prod.snd ∘ z j)) := hD.g p _ _ he (index_ok w Prod.fst hs fs hP fb p r z he hr hz)
        (FastV.map hs' fs' hz Prod.snd)
  exact FastV.zip hs' fs' hz (FastV.add hs' fs' fg fd) Prod.mk

theorem query_ok (hs : Short n s) (fs : FastN n e s) (hP : PlanOK n e P) (hD : JobOK n e D)
    (fa : FastV n e a) (fb : FastV n e b) (hd : ListOK n e (fun i j => vec (δ i j)))
    {J : Type} (p : J → I) {d : J → Val} (r : ∀ j, Fin (m (p j)))
    (z : ∀ j, Wrd (K × Cube L) (s (p j))) (he : Fast (n ∘ p) d (e ∘ p))
    (hr : FastN (n ∘ p) d (fun j => (r j).val)) (hz : FastV (n ∘ p) d z) :
    FastV (n ∘ p) d (fun j => query w (P (p j)) (D (p j)) (a (p j)) (b (p j)) (δ (p j))
      (r j) (z j)) := by
  have hs' := hs.comp p
  have fs' : FastN (n ∘ p) d (s ∘ p) := pullFast p he fs
  have fd : FastV (n ∘ p) d (fun j => δ (p j) (r j)) := hd p r he hr
  have fa' : FastV (n ∘ p) d (fun j => a (p j)) := pullFast p he fa
  have fl := FastV.sub hs' fs' fa' (FastV.map hs' fs' hz (chart w))
  have fr := index_ok w Prod.snd hs fs hP fb p r z he hr hz
  have ft := hD.tag p _ he (FastV.add hs' fs' fl fr)
  exact FastV.zip hs' fs' hz (FastV.add hs' fs' ft fd) Prod.mk

end Boost.Offset.Dense
