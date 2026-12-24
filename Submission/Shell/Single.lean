/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Route

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell
open Joint Offset Tensor

variable {G E C O I : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup C]
  [Fintype G] [Fintype E] [Fintype C] [Fintype O]
  {f d h t o J k b r : ℕ} {B : Board G E f d h t o} {L : Flag h J}
  (P : Panel B L b k O)

namespace Graph

theorem box_bound {m : ℕ} (D : Jobs G E C m) (S : Trip G E m →+ Wrd C m)
    (a : Wrd (Fin (J+1)) m) (u : Trip G E m)
    (M : ℕ) (hM : ∀ x y, ((D 0).wf x y).natAbs ≤ M ∧ ((D 0).wg x y).natAbs ≤ M) :
    (box B D S L a u).natAbs ≤ card (Point G E)^m * (card E^m * (M*M)) := by
  apply (Int.natAbs_sum_le _ _).trans
  apply le_trans (b := ∑ _ : Trip G E m, card E^m * (M*M))
  · apply Finset.sum_le_sum
    intro v _
    split
    · apply (Int.natAbs_sum_le _ _).trans
      apply le_trans (b := ∑ _ : Wrd E m, M*M)
      · apply Finset.sum_le_sum
        intro w _
        unfold term weight
        split
        · rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (hM _ _).1 (hM _ _).2
        · simp
      · simp [Wrd]
    · simp
  · simp [Trip,Wrd]

variable {n s : I → ℕ} {env : I → Val} (hk : 0 < k)
  {a : ∀ i, Wrd (Fin (J+1)) (k*s i)} (D : ∀ i, Jobs G E C (k*s i))
  (S : ∀ i, Trip G E (k*s i) →+ Wrd C (k*s i))
  (hs : Short n s) (fs : FastN n env s) (hd : JobsOK n env D)
  (hf : ShiftOK n (fun i => k*s i) env S) (fa : FastV n env a)

include hk hs fs hd hf fa in
theorem input (l : Bool) : Can n env (fun i => card (Wrd (Port G E C) k)^s i)
    (fun i => tabZ (line (a i) (D i) (S i) l)) := by
  have sk := hs.mul k
  have fk := (FastN.const k).mul fs
  have job : JobOK n env (fun i => D i 0) := hd.ok id (fun _ => 0) Can.id
    (FastV.const sk fk (0 : E))
  apply tabZ_ok _ hs fs
  intro Y p z x back fx
  let y := fun j => (route (a (p j))).symm (x j)
  have sp := hs.comp p
  have fp : FastN (n ∘ p) z (s ∘ p) := pullFast p back fs
  have sa := sp.mul k
  have fn := (FastN.const k).mul fp
  have fy : FastV (n ∘ p) z y := fast_perm_symm sa fn (r := fun j => a (p j))
    (pullFast p back fa) (fast_unbundle hk sp fp fx)
  have fg : FastV (n ∘ p) z (fun j => g (y j)) := FastV.map sa fn fy (fun x => x.1.1)
  have fe : FastV (n ∘ p) z (fun j => e (y j)) := FastV.map sa fn fy (fun x => x.1.2)
  have fc : FastV (n ∘ p) z (fun j => c (y j)) := FastV.map sa fn fy Prod.snd
  have fi : FastV (n ∘ p) z (fun j => ink (D (p j)) (S (p j)) l (g (y j)) (e (y j))) := by
    cases l
    · exact FastV.add sa fn (job.g p _ _ back fg fe)
        (hf p _ back (FastV.map sa fn fy (fun x => ((0,-x.1.2),x.1.1))))
    · exact FastV.add sa fn (job.f p _ _ back fg fe)
        (hf p _ back (FastV.map sa fn fy (fun x => (x.1,0))))
  apply (FastV.eq sa fn fc fi).iteZ _ (FastZ.const 0)
  cases l
  · exact job.wg p _ _ back fg fe
  · exact job.wf p _ _ back fg fe

include hk hs fs hd hf fa in
theorem out_fast (u : ∀ i, Trip G E (k*s i)) (fu : FastV n env u) :
    FastV n env (fun i => outKey P (a i) (D i) (S i) (u i)) := by
  let sk := hs.mul k
  let fk := (FastN.const k).mul fs
  have ft : FastV n env (fun i => τAt (u i)) := FastV.map sk fk fu fun x => x.1.2
  have fz : FastV n env (fun i => xAt (u i) + yAt (u i)) :=
    FastV.map sk fk fu fun x => x.1.1+x.2
  have fT : FastV n env (fun i => target (D i) (S i) (u i)) := FastV.add sk fk
    ((hd.ok id _ Can.id ft).tag id _ Can.id fz) (hf id u Can.id fu)
  exact FastV.zip hs fs (FastV.zip hs fs (fast_bundle hk hs fs (fast_perm sk fk fa fa))
    (fast_bundle hk hs fs (fast_perm sk fk fa fu)) P.key)
    (fast_bundle hk hs fs (fast_perm sk fk fa fT)) Prod.mk

end Graph

open Graph
set_option maxHeartbeats 1500000 in
theorem single (hk : 0 < k) (hr : 0 < r)
    (hx : card (Wrd (Port G E C) k) ≤ r) (hz : card (O × Wrd C k) ≤ r)
    (rank : PowerCheap (gate (C := C) P.accept) r) : Single B L b k r C := by
  intro I n s env D S a hs fs hd hf fa ha
  haveI : Nonempty O := ⟨P.key (fun _ => Fin.last J) 0⟩
  let v (l : Bool) (i : I) := line (a i) (D i) (S i) l
  have cv (l : Bool) : Can n env (fun i => r ^ s i) (fun i => tabZ (v l i)) :=
    (input hk D S hs fs hd hf fa l).le fun i => Nat.pow_le_pow_left hx _
  obtain ⟨scale,hscale,run⟩ := rank.bilin hr hx hx hz (gate_one P) (v true) (v false) hs
    (Fast.comp (Can.fst _ _) fs) (Fast.fst (Can.snd _ _)) (Fast.snd (Can.snd _ _))
  refine ⟨_,keep (serial (keep (parallel (cv true) (cv false))) run),?_⟩
  intro Y p z u back fu
  have sp := hs.comp p
  have fp : FastN (n ∘ p) z (s ∘ p) := pullFast p back.fst fs
  have shifted : ShiftOK (n ∘ p) (fun j => k*s (p j)) z (fun j => S (p j)) :=
    fun {_} q {_} x h => hf (p ∘ q) x (pullFast q h back.fst)
  have out := out_fast P hk (fun j => D (p j)) (fun j => S (p j)) sp fp
    (hd.pull p back.fst) shifted (a := fun j => a (p j)) (pullFast p back.fst fa) u fu
  let Q := fun j => box B (D (p j)) (S (p j)) L (a (p j)) (u j)
  let F := fun j => (scale : ℤ)^s (p j)
  have val : FastZ (n ∘ p) z (fun j => F j * Q j) := by
    apply (tabZ_get sp fp back.snd out).congr
    intro j
    exact congrArg (fun q => Val.num (F j * q))
      (routed_table P (a (p j)) (D (p j)) (S (p j)) (ha (p j)) (u j))
  have fF : FastZ (n ∘ p) z F := by
    simpa only [F,Nat.cast_pow,Function.comp_def] using (FastN.cast ((FastN.const scale).pow fp sp.slow))
  have pF : Poly (n ∘ p) (fun j => (F j).natAbs) := by
    simpa only [F,Int.natAbs_pow,Int.natAbs_natCast,Function.comp_def] using sp.pow scale
  have job : JobOK n env (fun i => D i 0) := hd.ok id (fun _ => 0) Can.id
    (FastV.const (hs.mul k) ((FastN.const k).mul fs) (0 : E))
  obtain ⟨M,pM,hM⟩ := job.bound
  have pQ : Poly (n ∘ p) (fun j => (Q j).natAbs) :=
    (((sp.mul k).pow (card (Point G E))).mul (((sp.mul k).pow (card E)).mul
      ((pM.mul pM).comp p))).mono fun j => box_bound _ _ _ _ (M (p j)) (hM (p j))
  apply (val.div fF (by simpa only [Int.natAbs_mul] using pF.mul pQ) pF).congr
  intro j; simp [F,Q,hscale.ne']

end Boost.Shell
