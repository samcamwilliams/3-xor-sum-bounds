/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Lists

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell.RowsOf
open Joint Offset Tensor Turn Pocket
open Mid (Bits)

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1300000

variable {G E I : Type} [AddCommGroup G] [AddCommGroup E] [Fintype G] [Fintype E]
  {f d h t o J b p a c : ℕ} [Fact p.Prime] (B : Board G E f d h t o)
  {L : Flag h J} (A : Point G E ≃+ Vec p a)
  {n s T : I → ℕ} {env : I → Val} (D : ∀ i, Jobs G E (Vec p c) (s i))
  (hs : Short n s) (fs : FastN n env s) (hw : WeightsOK L b n s env)
  (hd : JobsOK n env D)

include hs fs in
theorem fast_shift (M : ∀ i, Rows p (c*s i) (a*s i)) :
    ShiftOK n s (fun i => (env i).pair (matrix (M i))) (fun i => shear A (M i)) := by
  intro K u e x back fx
  have ss := hs.comp u
  have ff : FastN (n ∘ u) e (s ∘ u) := pullFast u back.fst fs
  have mat : MatrixOK (n ∘ u) (fun j => a*s (u j)) e (fun j => c*s (u j)) (fun j => M (u j)) :=
    ⟨ss.mul c,(FastN.const c).mul ff,back.snd⟩
  have encoded := Packing.fast_unpack ss ff (FastV.map ss ff fx A)
  exact Bridge.fast_pack ss ff (BasisSearch.push_fast (ss.mul a) ((FastN.const a).mul ff) mat _ encoded)

include hs fs hd hw in
theorem harvest (M : ∀ i, Rows p (c*s i) (a*s i))
    (hl : Listed n env T (fun i => (screen B L b A (D i)).hits (M i))
        (fun i x => .pair (vals ((screen B L b A (D i)).left x.val))
          (vals ((screen B L b A (D i)).right x.val)))) :
    ∃ d, Can n env T d ∧ Fast n d env ∧
      Read n s d (fun i => corr B (D i) (shear A (M i)) L b) := by
  let H := fun i => (screen B L b A (D i)).hits (M i)
  let u := (Sigma.fst : (Σ i, H i) → I)
  let x := fun z : Σ i, H i => z.2.val
  let e := withRow env (X := H) (fun i y => Val.pair (vals (xl B y.val)) (vals (xr B y.val)))
  have back : Fast (n ∘ u) e (env ∘ u) := Can.fst ..
  have ss := hs.comp u
  have ff : FastN (n ∘ u) e (s ∘ u) := pullFast u back fs
  have fa : FastV (n ∘ u) e (s := s ∘ u) (fun z => (x z).1.val) :=
    Fast.fst (Fast.fst (Can.snd ..))
  have fl : FastV (n ∘ u) e (s := s ∘ u) (fun z => (xl B (x z)).2.val) :=
    Fast.snd (Fast.fst (Can.snd ..))
  have fr : FastV (n ∘ u) e (s := s ∘ u) (fun z => (xr B (x z)).2.val) :=
    Fast.snd (Fast.snd (Can.snd ..))
  have fw : FastV (n ∘ u) e (s := s ∘ u) (fun z => (x z).2.1) := by
    apply (FastV.zip ss ff fa (FastV.zip ss ff fl fr Prod.mk) fun a p => unpack B a p.1 p.2).congr
    intro z
    exact congrArg vec (funext fun j => unpack_id B ((x z).1.val j) ((x z).2.1 j) ((x z).2.2 j))
  have fv : FastV (n ∘ u) e (s := s ∘ u) (fun z => (x z).2.2) := FastV.map ss ff fr Prod.snd
  have fd : FastV (n ∘ u) e (fun z => donor B (x z)) :=
    FastV.zip ss ff fa fw fun a w => B.pt (B.rotor.run a w)
  have fk := Radix.code_fast ss ff (FastV.map ss ff fw B.pt)
  have pk := Radix.code_poly ss (fun z => recv B (x z))
  have fg : FastP (n ∘ u) e (fun z => good B (x z)) := by
    let test (a : Septs h) (w : Body f d) := decide (B.mark a w)
    apply (FastV.eq ss ff (FastV.zip ss ff fa fw test) (FastV.const ss ff true)).congr
    intro z
    simp only [funext_iff,test,decide_eq_true_eq,good,Function.comp_apply,u]
    congr 2
  have job : JobOK n env (fun i => D i 0) := hd.ok id (fun _ => 0) Can.id
    (FastV.const hs fs (0 : E))
  have fh : FastZ (n ∘ u) e (fun z => weight (D (u z)) (donor B (x z)) (x z).2.2) :=
    FastZ.mul (job.wf u _ _ back (FastV.map ss ff fd fun d => d.1.1)
      (FastV.add ss ff (FastV.map ss ff fd fun d => d.1.2) fv))
      (job.wg u _ _ back (FastV.map ss ff fd Prod.snd) fv)
  have fv' : FastZ (n ∘ u) e (fun z => hitsWeight B (D (u z)) (x z)) :=
    fg.iteZ (FastZ.mul (hw.value u _ back fa) fh) (.const 0)
  let keys := fun i (z : H i) => hitsKey B z.val
  let wt := fun i (z : H i) => hitsWeight B (D i) z.val
  have hh := hl.hist keys wt fk pk fv'
  refine ⟨_,keep hh,Can.fst ..,?_⟩
  intro K p g w hg fw
  have fc := Radix.code_fast (hs.comp p) (pullFast p hg.fst fs) fw
  have ht : Fast (n ∘ p) g (fun i => histogram (keys (p i)) (wt (p i))) := hg.snd
  apply (Fast.read ht fc (Radix.code_poly (hs.comp p) w)).congr
  intro j
  exact congrArg Val.num (hits_sum B L b A (D (p j)) (M (p j)) (w j))

end Boost.Shell.RowsOf
