/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Paint.Left
import Submission.Paint.Right
import Submission.Paint.Card

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Paint
open Joint Offset Tensor Shell Turn Pocket Strip RowsOf
open Mid (Bits)

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2200000

variable {G E U I : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup U]
  [Fintype G] [Fintype E] [Fintype U]
  {f d h t o J b p a c : ℕ} [Fact p.Prime] (B : Board G (E × U) f d h t o) [Roster B]
  (K : G × E × U → RBits f d) {L : Flag h J} (A : Point G (E × U) ≃+ Vec p a)
  {n s T : I → ℕ} {env : I → Val} (Q : ∀ i, Jobs G E (U × Vec p c) (s i))
  (V : ∀ i, Tint G E U (s i)) (hs : Short n s) (fs : FastN n env s)
  (hw : WeightsOK L b n s env) (hq : JobsOK n env Q) (hv : TintOK n s env V)

include hs fs hw hq hv in
theorem visit (ht : ∀ i, 0 < T i) (hh : ∀ i, (7^h)^s i ≤ T i)
    (hl : ∀ i, (∑ x : Off L b (s i), ∏ j, (B.dual (x.val j)).card) * (card G * card E)^s i ≤ T i)
    (hb : Listed n env T (fun i => Keys B L b (s i)) (fun _ x => RowsOf.vals x))
    (hr : ∀ i, card {z : Keys B L b (s i) // okKey B K (Q i) (V i) z} * (card E)^s i ≤ T i)
    (hc : ∀ i, 2^(c*s i) * card {x : X L b (s i) (E × U) f d // eligible B K (Q i) (V i) x} ≤ p^(c*s i) * T i) :
    ∃ M : ∀ i, Rows p (c*s i) (a*s i), Can n env T (fun i => matrix (M i)) ∧
      Listed n (fun i => .pair (env i) (matrix (M i))) T (fun i => (reduced B K L b A (Q i) (V i)).hits (M i))
        (fun _ x => .pair (vals (xl B x.val.val)) (vals (xr B x.val.val))) := by
  have hy := list_left B hs fs hq hv hw hh hl
  have hz := list_right B K hs fs hq hv hb hr
  let D := fun i => film (Q i) (V i)
  have hd := film_ok hs fs hq hv
  let u := (Sigma.fst : (Σ i, {y : Y B L b (s i) // activeL B (Q i) (V i) y}) → I)
  let v := (Sigma.fst : (Σ i, {z : Z B L b (s i) // activeR B K (Q i) (V i) z}) → I)
  let e := withRow env (X := fun i => {y : Y B L b (s i) // activeL B (Q i) (V i) y}) (fun _ x => vals x.val)
  let g := withRow env (X := fun i => {z : Z B L b (s i) // activeR B K (Q i) (V i) z}) (fun _ x => vals x.val)
  have eu : Fast (n ∘ u) e (env ∘ u) := Can.fst ..
  have gv : Fast (n ∘ v) g (env ∘ v) := Can.fst ..
  have fu : FastN (n ∘ u) e (s ∘ u) := pullFast u eu fs
  have fv : FastN (n ∘ v) g (s ∘ v) := pullFast v gv fs
  have fx : FastV (n ∘ u) e (s := s ∘ u) (fun j => j.2.val.1.val) := Fast.fst (Can.snd ..)
  have fy : FastV (n ∘ v) g (s := s ∘ v) (fun j => j.2.val.1.val) := Fast.fst (Can.snd ..)
  have fL : FastV (n ∘ u) e (s := s ∘ u) (fun j => j.2.val.2.val) := Fast.snd (Can.snd ..)
  have fR : FastV (n ∘ v) g (s := s ∘ v) (fun j => j.2.val.2.val) := Fast.snd (Can.snd ..)
  have fkl := FastV.zip (hs.comp u) fu fx fL (fun x y => (x,lk y))
  have fkr := FastV.zip (hs.comp v) fv fy fR (fun x y => (x,rk B x y))
  have job : JobOK n env (fun i => D i 0) := hd.ok id (fun _ => 0) Can.id
    (FastV.const hs fs (0 : E × U))
  have fl := Packing.fast_unpack (hs.comp u) fu (job.f u _ _ eu
      (FastV.zip (hs.comp u) fu fx fL fun x y => (lhs B x y).1)
      (FastV.zip (hs.comp u) fu fx fL fun x y => (lhs B x y).2))
  have job' := hd.ok v _ gv (FastV.map (hs.comp v) fv fR fun z => (B.R z.1.1).2)
  have tag := job'.tag id _ Can.id (FastV.map (hs.comp v) fv fR fun z => (B.R z.1.1).1)
  have fr := Packing.fast_unpack (hs.comp v) fv (FastV.sub (hs.comp v) fv tag
      (job.g v _ _ gv (FastV.zip (hs.comp v) fv fy fR fun x y => B.see x y.1)
        (FastV.map (hs.comp v) fv fR Prod.snd)))
  have dl := Packing.fast_unpack (hs.comp u) fu (FastV.zip (hs.comp u) fu fx fL fun x y => A (ld B x y))
  have dr := Packing.fast_unpack (hs.comp v) fv (FastV.zip (hs.comp v) fv fy fR fun x y => A (rd B x y))
  have pl := Radix.code_poly (hs.comp u) (fun z j => (z.2.val.1.val j,lk (z.2.val.2.val j)))
  have pr := Radix.code_poly (hs.comp v) (fun z j => (z.2.val.1.val j,rk B (z.2.val.1.val j) (z.2.val.2.val j)))
  have theorem1 := pass_goal (I := I) (p := p) (n := n) (e := env) (t := T) (a := fun i => a*s i)
    (c := fun i => c*s i) (X := fun i => {x : X L b (s i) (E × U) f d // eligible B K (Q i) (V i) x}) (Y := fun i => {y : Y B L b (s i) // activeL B (Q i) (V i) y})
    (Z := fun i => {z : Z B L b (s i) // activeR B K (Q i) (V i) z}) (fy := fun _ x => vals x.val) (fz := fun _ x => vals x.val)
    (fun i => reduced B K L b A (Q i) (V i)) (hs.mul a) ((FastN.const a).mul fs)
    (hs.mul c) ((FastN.const c).mul fs) ht hc
  exact theorem1 hy hz (Radix.code_fast (hs.comp u) fu fkl) pl
    (Radix.code_fast (hs.comp v) fv fkr) pr fl fr dl dr

include hs fs hw hq hv in
theorem gather (hc : Canonical B K) (M : ∀ i, Rows p (c*s i) (a*s i))
    (hl : Listed n env T (fun i => (reduced B K L b A (Q i) (V i)).hits (M i))
      (fun _ x => .pair (vals (xl B x.val.val)) (vals (xr B x.val.val)))) :
    ∃ d, Can n env T d ∧ Fast n d env ∧
      ∀ {Y : Type} (u : Y → I) {e : Y → Val} (w : ∀ j, Trip G (E × U) (s (u j))),
        Fast (n ∘ u) e (d ∘ u) → FastV (n ∘ u) e w → (∀ j, wanted (Q (u j)) (V (u j)) (w j)) →
        FastZ (n ∘ u) e (fun j => corr B (film (Q (u j)) (V (u j))) (shear A (M (u j))) L b (w j)) := by
  let D := fun i => film (Q i) (V i)
  have hd := film_ok hs fs hq hv
  let H := fun i => (reduced B K L b A (Q i) (V i)).hits (M i)
  let u := (Sigma.fst : (Σ i, H i) → I)
  let x := fun z : Σ i, H i => z.2.val.val
  let e := withRow env (X := H) (fun i y => Val.pair (vals (xl B y.val.val)) (vals (xr B y.val.val)))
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
    (FastV.const hs fs (0 : E × U))
  have fh : FastZ (n ∘ u) e (fun z => weight (D (u z)) (donor B (x z)) (x z).2.2) :=
    FastZ.mul (job.wf u _ _ back (FastV.map ss ff fd fun d => d.1.1)
      (FastV.add ss ff (FastV.map ss ff fd fun d => d.1.2) fv))
      (job.wg u _ _ back (FastV.map ss ff fd Prod.snd) fv)
  have fv' : FastZ (n ∘ u) e (fun z => hitsWeight B (D (u z)) (x z)) :=
    fg.iteZ (FastZ.mul (hw.value u _ back fa) fh) (.const 0)
  let keys := fun i (z : H i) => hitsKey B z.val.val
  let wt := fun i (z : H i) => hitsWeight B (D i) z.val.val
  have hh := hl.hist keys wt fk pk fv'
  refine ⟨_,keep hh,Can.fst ..,?_⟩
  intro Y p g w hg fw hwant
  have fc := Radix.code_fast (hs.comp p) (pullFast p hg.fst fs) fw
  have ht : Fast (n ∘ p) g (fun i => histogram (keys (p i)) (wt (p i))) := hg.snd
  apply (Fast.read ht fc (Radix.code_poly (hs.comp p) w)).congr
  intro j
  exact congrArg Val.num (reduced_sum B K hc L b A (Q (p j)) (V (p j)) (M (p j)) (w j) (hwant j))

end Boost.Paint
