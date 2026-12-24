/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Paint.Survey
import Submission.Paint.SelectProof
import Submission.Paint.Fee
import Submission.Paint.Equal

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Paint
open Joint Offset Tensor Shell Turn Pocket Strip
open Mid (Bits)

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2000000

variable {G E C I O : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup C]
  [Fintype G] [Fintype E] [Fintype C] [AddCommGroup O] [Fintype O]
  {p a l f d h t o J b cost price W γ χ T : ℕ} [Fact p.Prime]
  (B : Board G (E × Vec p l) f d h t o) [Roster B] (K : G × E × Vec p l → RBits f d)
  {L : Flag h J} (A : (G × E) ≃+ Vec p a)
  {n s : I → ℕ} {env : I → Val}
  (D : ∀ i, Jobs G E (Vec p l × C) (s i))
  (hs : Short n s) (fs : FastN n env s) (hd : JobsOK n env D)

theorem Weights {n s : I → ℕ} {e : I → Val} (hw : WeightsOK L b n s e) {Y : Type}
    (p : Y → I) {env : Y → Val} (back : Fast (n ∘ p) env (e ∘ p)) :
    WeightsOK L b (n ∘ p) (s ∘ p) env :=
  ⟨fun {_} u {_} x h => hw.coef (p ∘ u) x (pullFast u h back),
    fun {_} u {_} x h => hw.value (p ∘ u) x (pullFast u h back),
    fun {_} u {_} x h => hw.live (p ∘ u) x (pullFast u h back)⟩

theorem encoded_ok (A : (G × E) ≃+ Vec p a) {M : ∀ i, Rows p (l*s i) (a*s i+1)}
    (hs : Short n s) (fs : FastN n env s) (fm : Fast n env (fun i => matrix (M i))) :
    TintOK n s env (fun i => encoded A (M i)) := by
  have hm : MatrixOK n (fun i => a*s i+1) env (fun i => l*s i) M :=
    ⟨hs.mul l,(FastN.const l).mul fs,fm⟩
  have sz := (hs.mul a).add (Short.const 1)
  have fz := ((FastN.const a).mul fs).add (FastN.const 1)
  have zero := addr_fast A hs fs (FastV.const hs fs 0)
  refine ⟨Bridge.fast_pack hs fs (BasisSearch.push_fast sz fz hm _ zero),?_⟩
  intro Y u e x back fx
  have fp := pullFast u back fs
  exact Bridge.fast_pack (hs.comp u) fp (BasisSearch.push_fast (sz.comp u) (pullFast u back fz)
    (hm.pull u back) _ (FastV.sub (sz.comp u) (pullFast u back fz)
      (addr_fast A (hs.comp u) fp fx) (pullFast u back zero)))

include hs fs hd in
theorem sweep (F : Album O B.rotor) (hw : WeightsOK L b n s env) (hT : 0 < T) (W : ℕ)
    (hx : addition (G × G × E × Vec p l) cost) (hcost : card (G × G × E × Vec p l) ≤ cost)
    (ho : addition (O × Septs h) price) (hprice : card (O × Septs h) ≤ price)
    (tc : cost ≤ T) (tp : price ≤ T) (tb : card (Body f d) ≤ T)
    (hg : ∀ i, card (Keys B L b (s i)) ≤ γ^s i) (hf : ∀ i, card (Trials B K L b (s i)) ≤ χ^s i)
    (hy : Listed n env (fun i => T^s i) (fun i => Keys B L b (s i)) (fun _ x => RowsOf.vals x)) :
    ∃ M : ∀ i, Rows p (l*s i) (a*s i+1), Can n env (fun i => T^s i) (fun i => matrix (M i)) ∧
      ∀ i, let Q := contest B K L b A (D i)
        p^(2*(l*s i))*(Q.pairs (M i)+W^s i*Q.singles (M i)) ≤
          4^(l*s i)*(card (Trials B K L b (s i))+p^(l*s i)*(γ*card E*p^l)^s i+
            p^(l*s i)*W^s i*card (Singles B L b (s i))) := by
  let amt := γ*card E*p^l
  refine select_goal (time := fun i => T^s i) (B := fun i => amt^s i) (W := fun i => W^s i)
    (fun i => contest B K L b A (D i)) (hs.mul a) ((FastN.const a).mul fs) (hs.mul l)
    ((FastN.const l).mul fs) (fun _ => pow_pos hT _) ((hs.pow χ).mono hf)
    ((hs.pow γ).mono (fun i => (Fintype.card_subtype_le _).trans (hg i)))
    (hs.pow W) (hs.pow amt) (fun i j M hj => (same_bound B K L b A (D i) M hj).trans ?_) ?_
  · unfold amt
    rw [mul_pow,mul_pow,pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hg i))
  intro Y u e j M back hm hj
  have ss := hs.comp u
  have fp := pullFast u back fs
  have left := pairs_can B K A (fun y => D (u y)) M ss fp (hd.pull u back) hm hj F (Weights hw u back)
    fee_goal hx hcost ho hprice (time := fun y => T^s (u y)) (fun _ => Nat.pow_le_pow_left tc _)
    (fun _ => Nat.pow_le_pow_left tp _) (fun _ => Nat.pow_le_pow_left tb _)
  have right := singles_can B K A (fun y => D (u y)) M ss fp (hd.pull u back) hm hj (hy.pull u back)
  let Q := fun y => contest B K L b A (D (u y))
  let z y := (e y).pair ((Val.nat ((Q y).pairs (M y))).pair (Val.nat ((Q y).singles (M y))))
  have ep : Fast (n ∘ u) z e := Can.fst ..
  have sl := ss.mul l
  have fc := (FastN.const l).mul fp
  have fc' := (FastN.const 2).mul fc
  have m1 := fc.sub hm.len sl.poly hm.short.poly
  have m2 := fc'.sub hm.len (sl.mul 2).poly hm.short.poly
  have power := FastN.const (n := n ∘ u) (e := e) p
  have z1 := power.pow ((FastN.const 2).mul m1)
    (((sl.mono (g := fun y => l*s (u y)-j y) (fun _ => Nat.sub_le _ _)).mul 2).slow)
  have z2 := power.pow m2 (((sl.mul 2).mono (fun _ => Nat.sub_le _ _)).slow)
  have C1 := Fast.comp ep (power.pow fc sl.slow)
  have C2 := Fast.comp ep (z1.mul ((FastN.const amt).pow fp ss.slow))
  have C3 := Fast.comp ep (z2.mul ((FastN.const W).pow fp ss.slow))
  exact Search.post (keep (parallel left right))
    (FastN.add (FastN.add (FastN.mul C1 (Fast.fst (Can.snd ..))) C2)
      (FastN.mul C3 (Fast.snd (Can.snd ..))))

end Boost.Paint
