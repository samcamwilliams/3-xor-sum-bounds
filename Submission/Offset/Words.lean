/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.Task

noncomputable section
open scoped Classical
namespace Boost
open Offset Tensor

variable {I J : Type} {n m s : I → ℕ} {e : I → Val} {d : J → Val}
  {A B C G E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype G] [Fintype E]
  {x y : ∀ i, Wrd A (s i)} {v : ∀ i, Wrd B (s i)}

theorem FastV.atIdx (ps : Poly n s) (hx : FastV n e x) :
    FastF (n ∘ Sigma.fst) (ext e s) (fun j => x j.1 j.2) := by
  have h : FastV (n ∘ Sigma.fst) (ext e s) (fun j => x j.1) := Fast.extend hx s
  exact h.get (fun j => j.2) FastN.idx (ps.comp Sigma.fst)

theorem FastV.map (hs : Short n s) (fs : FastN n e s) (hx : FastV n e x) (f : A → B) :
    FastV n e (fun i => f ∘ x i) :=
  FastV.tab fs hs.slow _ ((FastV.atIdx hs.poly hx).map f)

theorem FastV.zip (hs : Short n s) (fs : FastN n e s) (hx : FastV n e x) (hv : FastV n e v)
    (f : A → B → C) : FastV (s := s) n e (fun i t => f (x i t) (v i t)) :=
  FastV.tab fs hs.slow _ ((FastV.atIdx hs.poly hx).zip (FastV.atIdx hs.poly hv) f)

theorem FastV.add [Add A] (hs : Short n s) (fs : FastN n e s) (hx : FastV n e x)
    (hy : FastV n e y) : FastV n e (fun i => x i + y i) :=
  FastV.zip hs fs hx hy (· + ·)

theorem FastV.sub [Sub A] (hs : Short n s) (fs : FastN n e s) (hx : FastV n e x)
    (hy : FastV n e y) : FastV n e (fun i => x i - y i) :=
  FastV.zip hs fs hx hy (· - ·)

theorem FastV.const (hs : Short n s) (fs : FastN n e s) (a : A) :
    FastV (s := s) n e (fun _ _ => a) := FastV.tab fs hs.slow _ (.const a)

theorem FastV.eq (hs : Short n s) (fs : FastN n e s) (hx : FastV n e x) (hy : FastV n e y) :
    FastP n e (fun i => x i = y i) := by
  have pc (z : ∀ i, Wrd A (s i)) : Poly n (fun i => Radix.code (z i)) :=
    (hs.pow (Fintype.card A)).mono fun i => ((Radix.all (s i)).symm (z i)).isLt.le
  simpa only [Radix.code_injective.eq_iff] using
    FastN.eq (Radix.code_fast hs fs hx) (Radix.code_fast hs fs hy) (pc x) (pc y)

namespace Offset

theorem ListOK.pull {f : ∀ i, Fin (m i) → Val} (h : ListOK n e f) (p : J → I)
    (he : Fast (n ∘ p) d (e ∘ p)) : ListOK (n ∘ p) d (fun j => f (p j)) := by
  intro R q env r hd hr
  exact h (p ∘ q) r (pullFast q hd he) hr

theorem AnswersOK.pull {f : ∀ i, Fin (m i) → Wrd A (s i) → ℤ} (h : AnswersOK n e f)
    (p : J → I) (he : Fast (n ∘ p) d (e ∘ p)) : AnswersOK (n ∘ p) d (fun j => f (p j)) := by
  intro R q env r z hd hr hz
  exact h (p ∘ q) r z (pullFast q hd he) hr hz

theorem TableOK.pull {f : ∀ i, Wrd G (s i) → Wrd E (s i) → Val} (h : TableOK n e f)
    (p : J → I) (he : Fast (n ∘ p) d (e ∘ p)) : TableOK (n ∘ p) d (fun j => f (p j)) := by
  intro R q env u v hd hu hv
  exact h (p ∘ q) u v (pullFast q hd he) hu hv

theorem JobOK.pull {D : ∀ i, Job G E C (s i)} (h : JobOK n e D) (p : J → I)
    (he : Fast (n ∘ p) d (e ∘ p)) : JobOK (n ∘ p) d (fun j => D (p j)) := by
  refine ⟨TableOK.pull h.f p he, TableOK.pull h.g p he, TableOK.pull h.wf p he,
    TableOK.pull h.wg p he, ?_, ?_⟩
  · intro R q env u hd hu
    exact h.tag (p ∘ q) u (pullFast q hd he) hu
  · obtain ⟨b,pb,hb⟩ := h.bound
    exact ⟨b ∘ p,pb.comp p,fun _ => hb _⟩

theorem PlanOK.pull {L : ℕ} {P : ∀ i, Plan G L (m i) (s i)} (h : PlanOK n e P) (p : J → I)
    (he : Fast (n ∘ p) d (e ∘ p)) : PlanOK (n ∘ p) d (fun j => P (p j)) :=
  ⟨ListOK.pull h.masks p he,ListOK.pull h.offsets p he⟩

end Offset
end Boost
