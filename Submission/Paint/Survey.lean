/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Paint.Orbit

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Paint
open Joint Offset Tensor Shell Turn Pocket Strip
open Mid (Bits)

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

variable {G E C I O : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup C]
  [Fintype G] [Fintype E] [Fintype C] [AddCommGroup O] [Fintype O]
  {p a l f d h t o J b cost price : ℕ} [Fact p.Prime]
  (B : Board G (E × Vec p l) f d h t o) (K : G × E × Vec p l → RBits f d)
  {L : Flag h J} (A : (G × E) ≃+ Vec p a)
  {n s time j : I → ℕ} {env : I → Val}
  (D : ∀ i, Jobs G E (Vec p l × C) (s i)) (M : ∀ i, Rows p (j i) (a*s i+1))
  (hs : Short n s) (fs : FastN n env s)
  (hd : JobsOK n env D) (hm : MatrixOK n (fun i => a*s i+1) env j M) (hj : ∀ i, j i ≤ l*s i)

include hs fs hd hm hj in
theorem accept_fast {x : ∀ i, Wrd (G × E × Vec p l) (s i)} (fx : FastV n env x) :
    FastP n env (fun i => accept A (D i) (M i) (x i)) := by
  have fy := FastV.map hs fs fx (fun r => (r.1,r.2.1))
  have test := BasisSearch.push_fast ((hs.mul a).add (Short.const 1))
    (((FastN.const a).mul fs).add (FastN.const 1)) hm _ (addr_fast A hs fs fy)
  have job : JobOK n env (fun i => D i (fst (snd (x i)))) := hd.ok id _ Can.id
    (FastV.map hs fs fx fun r => r.2.1)
  have val := job.tag id _ Can.id (FastV.map hs fs fx Prod.fst)
  have rhs := PassBuild.front_fast (hs.mul l) hm.short hm.len hj
    (Packing.fast_unpack hs fs (FastV.sub hs fs (FastV.map hs fs fx fun r => r.2.2)
      (FastV.map hs fs val Prod.fst)))
  exact FastV.eq hm.short hm.len test rhs

theorem sieved_fast {U : Type} [AddCommGroup U] (B : Board G (E × U) f d h t o) [Roster B]
    (hs : Short n s) (fs : FastN n env s) :
    FastP (n ∘ Sigma.fst) (withRow env (X := fun i => Keys B L b (s i)) (fun _ => RowsOf.vals))
      (fun z => sieved B z.2) := by
  let u := (Sigma.fst : (Σ i, Keys B L b (s i)) → I)
  let e := withRow env (X := fun i => Keys B L b (s i)) (fun _ => RowsOf.vals)
  have back : Fast (n ∘ u) e (env ∘ u) := Can.fst ..
  have fw : FastV (n ∘ u) e (s := s ∘ u) (fun z => z.2.2.val) := Fast.snd (Can.snd ..)
  have fa : FastV (n ∘ u) e (s := s ∘ u) (fun z => z.2.1.val) := Fast.fst (Can.snd ..)
  have fp := pullFast u back fs
  have ss := hs.comp u
  apply (FastV.eq ss fp (FastV.zip ss fp fa fw fun a w => decide (Sieve B a w))
    (FastV.const ss fp true)).congr
  intro z
  simp only [funext_iff,decide_eq_true_eq,sieved,Function.comp_apply,u]
  congr 2

variable [Roster B]

include hs fs hd hm hj in
theorem singles_can (hy : Listed n env time (fun i => Keys B L b (s i)) (fun _ x => RowsOf.vals x)) :
    Can n env time (fun i => .nat ((contest B K L b A (D i)).singles (M i))) := by
  have filtered := hy.filter (fun _ => sieved B) (sieved_fast B hs fs)
  let u := (Sigma.fst : (Σ i, Singles B L b (s i)) → I)
  let e := withRow env (X := fun i => Singles B L b (s i)) (fun _ x => RowsOf.vals x.val)
  have back : Fast (n ∘ u) e (env ∘ u) := Can.fst ..
  have fw : FastV (n ∘ u) e (s := s ∘ u) (fun z => z.2.val.2.val) := Fast.snd (Can.snd ..)
  have fp := pullFast u back fs
  have test := accept_fast A (fun z => D (u z)) (fun z => M (u z)) (hs.comp u) fp
    (hd.pull u back) (hm.pull u back) (fun z => hj (u z)) (FastV.map (hs.comp u) fp fw fun w => B.R w.1)
  apply (filtered.sum (fun i y => if accept A (D i) (M i) (arrival B y.val.2.val) then 1 else 0)
    (test.iteZ (.const 1) (.const 0))).congr
  intro i
  simp only [Val.nat,Contest.singles,contest,assess,Nat.cast_sum,accept]
  congr 2; funext x
  by_cases eq : push (M i) (addr A (site (arrival B x.val.2.val))) =
      front (j i) (Packing.unpack (req (D i) (arrival B x.val.2.val))) <;> simp [eq]

include hs fs hd hm hj in
theorem pairs_can (F : Album O B.rotor) (hw : WeightsOK L b n s env)
    (oracle : FeeGoal) (hx : addition (G × G × E × Vec p l) cost)
    (hcost : card (G × G × E × Vec p l) ≤ cost)
    (ho : addition (O × Septs h) price) (hprice : card (O × Septs h) ≤ price)
    (tc : ∀ i, cost^s i ≤ time i) (tp : ∀ i, price^s i ≤ time i) (tb : ∀ i, card (Body f d)^s i ≤ time i) :
    Can n env time (fun i => .nat ((contest B K L b A (D i)).pairs (M i))) := by
  obtain ⟨q,cq,read⟩ := oracle A D M hx hcost hs fs hd hm hj
  let z := fun i => (env i).pair (q i)
  have back : Fast n z env := Can.fst ..
  have ff := Fast.comp back fs
  have cl : Can n z (fun i => price^s i) (fun i => tabZ (label (O := O) (s := s i) L b)) := by
    refine (tabZ_ok _ hs ff ?_).le fun i => Nat.pow_le_pow_left hprice _
    intro Y p e x he fx
    have ss := hs.comp p
    have fp := pullFast p he ff
    have hz := FastV.eq ss fp (FastV.map ss fp fx Prod.fst) (FastV.const ss fp (0 : O))
    have hv := hw.live p _ he.fst (FastV.map ss fp fx fun x => -x.2)
    exact (hz.and hv).iteZ (.const 1) (.const 0)
  have cr : Can n z (fun i => price^s i) (fun i => tabZ (roll B A (D i) (M i) F)) := by
    refine (tabZ_ok _ hs ff ?_).le fun i => Nat.pow_le_pow_left hprice _
    intro Y p e x he fx
    have ss := hs.comp p
    have fp := pullFast p he ff
    have pass : FastP (n ∘ p) e (fun z => passes B (F.load ∘ x z)) := by
      apply (FastV.eq ss fp (FastV.map ss fp fx fun u => decide (SelectedSource B (F.load u)))
        (FastV.const ss fp true)).congr
      intro z
      simp only [funext_iff,decide_eq_true_eq,passes,Function.comp_apply]
      congr 2
    exact pass.iteZ (FastN.cast (read p _ _ he.snd (FastV.map ss fp fx fun x => B.R (F.load x).1)
      (FastV.map ss fp fx fun x => B.K (F.load x)))) (.const 0)
  have cm := mix_can ho hprice hs ff (fun _ => label L b) (fun i => roll B A (D i) (M i) F)
    (Poly.const 1) (hs.pow (card E)) (by intro i x; unfold label; split <;> simp)
    (fun _ _ => mass_le _ _ _ _ _) cl cr
  let y := fun i => (env i).pair (tabZ (mix (label L b) (roll B A (D i) (M i) F)))
  have hy : Fast n y env := Can.fst ..
  have enum := Listed.words (Body f d) hs (Fast.comp hy fs)
  let u := (Sigma.fst : (Σ i, Wrd (Body f d) (s i)) → I)
  let e := withRow y (X := fun i => Wrd (Body f d) (s i)) (fun _ => vec)
  have he : Fast (n ∘ u) e (y ∘ u) := Can.fst ..
  have fw : FastV (n ∘ u) e (s := s ∘ u) (fun z => z.2) := Can.snd ..
  have ss := hs.comp u
  have fp := pullFast u he.fst fs
  have fr : FastP (n ∘ u) e (fun z => ∀ i, okRow B K (z.2 i).1) := by
    apply (FastV.eq ss fp (FastV.map ss fp fw Prod.fst) (FastV.map ss fp fw (fun w => K (B.R w.1)))).congr
    intro i; simp only [funext_iff,okRow,Function.comp_apply,u]; congr 2
  have fa := accept_fast A (fun z => D (u z)) (fun z => M (u z)) ss fp
    (hd.pull u he.fst) (hm.pull u he.fst) (fun z => hj (u z)) (FastV.map ss fp fw fun w => B.R w.1)
  have fv := tabZ_get ss fp (f := fun z => mix (label L b) (roll B A (D (u z)) (M (u z)) F))
    he.snd (FastV.map ss fp fw F.path)
  refine serial (keep (serial (keep (cq.le tc)) (cm.le tp)))
    (((enum.sum (fun i => incoming B K L b A (D i) (M i) F)
      ((fr.and fa).iteZ fv (.const 0))).le tb).congr ?_)
  intro i; exact congrArg Val.num (total_pairs B K L b A (D i) (M i) F)

end Boost.Paint
