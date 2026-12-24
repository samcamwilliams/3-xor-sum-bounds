/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Screen
import Submission.Shell.PassProof

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell.RowsOf
open Joint Offset Tensor Turn Pocket
open Mid (Bits)
open Mid.FrameBuild (bits_card)

set_option synthInstance.maxSize 1024

variable {G E I : Type} [AddCommGroup G] [AddCommGroup E] [Fintype G] [Fintype E]
  {f d h t o J b p a c : ℕ} [Fact p.Prime] (B : Board G E f d h t o)
  {L : Flag h J} (A : Point G E ≃+ Vec p a)
  {n s T : I → ℕ} {env : I → Val} (D : ∀ i, Jobs G E (Vec p c) (s i))

variable (hs : Short n s) (fs : FastN n env s) (hw : WeightsOK L b n s env)

include hs fs hw in
theorem side {V : Type} [Fintype V] [DecidableEq V] (U : Septs h → Finset V)
    (hh : ∀ i, (7^h)^(s i) ≤ T i)
    (cost : ∀ i, (∑ x : Off L b (s i), ∏ j, (U (x.val j)).card) ≤ T i) :
    Listed n env T (fun i => Side L b (s i) U) (fun _ x => vals x) := by
  have fo : Listed n env (fun i => (7^h)^s i) (fun i => Off L b (s i)) (fun _ x => vec x.val) := by
    rw [← septs_card]
    exact (Listed.words (Septs h) hs fs).filter (fun _ => live L b)
      (hw.live (Sigma.fst : (Σ i, Wrd (Septs h) (s i)) → I) (fun j => j.2) (Can.fst ..) (Can.snd ..))
  let Z := Σ i, Off L b (s i)
  let u := (Sigma.fst : Z → I)
  let e := withRow env (X := fun i => Off L b (s i)) (fun _ x => vec x.val)
  have ff : FastN (n ∘ u) e (s ∘ u) := pullFast u (Can.fst ..) fs
  have fx : FastV (n ∘ u) e (s := s ∘ u) (fun j => j.2.val) := Can.snd ..
  have inner := Listed.enum (hs.comp u) ff (fun z j => U (z.2.val j)) (FastV.map (hs.comp u) ff fx U)
  exact (fo.bind inner).mono (Within.add (.of_le hh) (.of_le cost))

variable (hd : JobsOK n env D)

set_option maxHeartbeats 550000 in
include hs fs hd hw in
theorem scan (ht : ∀ i, 0 < T i) (hh : ∀ i, (7^h)^s i ≤ T i)
    (hl : ∀ i, (∑ x : Off L b (s i), ∏ j, (B.dual (x.val j)).card) * (card G * card E)^s i ≤ T i)
    (hr : ∀ i, (∑ x : Off L b (s i), ∏ j, B.rotor.area (x.val j)) * (card E)^s i ≤ T i)
    (hc : ∀ i, 2^(c*s i) * card (X L b (s i) E f d) ≤ p^(c*s i) * T i) :
    ∃ M : ∀ i, Rows p (c*s i) (a*s i), Can n env T (fun i => matrix (M i)) ∧
      Listed n (fun i => .pair (env i) (matrix (M i))) T (fun i => (screen B L b A (D i)).hits (M i))
        (fun i x => .pair (vals ((screen B L b A (D i)).left x.val))
          (vals ((screen B L b A (D i)).right x.val))) := by
  have hy := side hs fs hw (ls B) hh (fun i => by
    simpa only [ls,Finset.card_product,Finset.card_univ,Fintype.card_prod,
      Finset.prod_mul_distrib,Finset.prod_const,Fintype.card_fin,Finset.sum_mul,mul_pow] using hl i)
  have hz := side hs fs hw (rs B) hh (fun i => by
    simpa only [rs,Finset.card_product,Finset.card_univ,Rotor.area,
      Finset.prod_mul_distrib,Finset.prod_const,Fintype.card_fin,Finset.sum_mul] using hr i)
  let u := (Sigma.fst : (Σ i, Y B L b (s i)) → I)
  let v := (Sigma.fst : (Σ i, Z B L b (s i)) → I)
  let e := withRow env (X := fun i => Y B L b (s i)) (fun _ => vals)
  let g := withRow env (X := fun i => Z B L b (s i)) (fun _ => vals)
  have eu : Fast (n ∘ u) e (env ∘ u) := Can.fst ..
  have gv : Fast (n ∘ v) g (env ∘ v) := Can.fst ..
  have fu : FastN (n ∘ u) e (s ∘ u) := pullFast u eu fs
  have fv : FastN (n ∘ v) g (s ∘ v) := pullFast v gv fs
  have fx : FastV (n ∘ u) e (s := s ∘ u) (fun j => j.2.1.val) := Fast.fst (Can.snd ..)
  have fy : FastV (n ∘ v) g (s := s ∘ v) (fun j => j.2.1.val) := Fast.fst (Can.snd ..)
  have fL : FastV (n ∘ u) e (s := s ∘ u) (fun j => j.2.2.val) := Fast.snd (Can.snd ..)
  have fR : FastV (n ∘ v) g (s := s ∘ v) (fun j => j.2.2.val) := Fast.snd (Can.snd ..)
  have fkl := FastV.zip (hs.comp u) fu fx fL (fun x y => (x,lk y))
  have fkr := FastV.zip (hs.comp v) fv fy fR (fun x y => (x,rk B x y))
  have job : JobOK n env (fun i => D i 0) := hd.ok id (fun _ => 0) Can.id
    (FastV.const hs fs (0 : E))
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
  have pl := Radix.code_poly (hs.comp u) (fun z j => (z.2.1.val j,lk (z.2.2.val j)))
  have pr := Radix.code_poly (hs.comp v) (fun z j => (z.2.1.val j,rk B (z.2.1.val j) (z.2.2.val j)))
  have theorem1 := pass_goal (I := I) (p := p) (n := n) (e := env) (t := T) (a := fun i => a*s i)
    (c := fun i => c*s i) (X := fun i => X L b (s i) E f d) (Y := fun i => Y B L b (s i))
    (Z := fun i => Z B L b (s i)) (fy := fun _ => vals) (fz := fun _ => vals)
    (fun i => screen B L b A (D i)) (hs.mul a) ((FastN.const a).mul fs)
    (hs.mul c) ((FastN.const c).mul fs) ht hc
  exact theorem1 hy hz (Radix.code_fast (hs.comp u) fu fkl) pl
    (Radix.code_fast (hs.comp v) fv fkr) pr fl fr dl dr

end Boost.Shell.RowsOf
