/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Lock.Sites
import Submission.Phase.Complete

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell
open Turn.Tilt Pocket.Placement
open Mid (Bits)

set_option maxHeartbeats 1500000

variable {n : ℕ} (hc : Valid) (s t : Form n) (a : Shifts n)
    (A : Phase.Income (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n) (630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) (250156376414658612369391272432266309553605493604229443214727253361473302370553405096101542041449486*n))

private theorem fiberSize {m : ℕ} (q : Loc n → Prop) [DecidablePred q]
    (e : Fin m ≃ {x // q x}) (i : Turn.Tilt.Idx n) :
    Phase.size (fun j => (e j).val.1) i = card {k // q (i,k)} := by
  let f (j : {j // (e j).val.1 = i}) : {k // q (i,k)} :=
    ⟨(e j.val).val.2, by
      have h : (i,(e j.val).val.2) = (e j.val).val := Prod.ext j.property.symm rfl
      rw [h]; exact (e j.val).property⟩
  apply Fintype.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro j k h
    exact Subtype.ext (e.injective (Subtype.ext (Prod.ext (j.property.trans k.property.symm)
      (congrArg Subtype.val h))))
  · intro k
    refine ⟨⟨e.symm ⟨(i,k.val),k.property⟩, by simp⟩, ?_⟩
    exact Subtype.ext (by simp [f])

theorem rowIdx_size (i : Turn.Tilt.Idx n) :
    Phase.size (rowIdx hc s) i = 7 - (![1,2,3,4] (flag s.1 i) : ℕ) := by
  unfold rowIdx
  rw [fiberSize (fun x => ¬mask s x), Fintype.card_subtype_compl,
    Fintype.card_subtype, Finset.card_filter, show card Pos = 7 by decide,
    ← hc (flag s.1 i) (s.2 i)]

theorem srcIdx_size (i : Turn.Tilt.Idx n) :
    Phase.size (srcIdx hc s) i = (![1,2,3,4] (flag s.1 i) : ℕ) := by
  unfold srcIdx
  rw [fiberSize (mask s), Fintype.card_subtype, Finset.card_filter,
    ← hc (flag s.1 i) (s.2 i)]

private theorem counts_sum {m d : ℕ} (f : Fin m → Fin d) (x : Bits m) (i : Fin d) :
    Phase.counts f x i = ∑ j, if f j = i then (if x j ≠ 0 then 1 else 0 : ℕ) else 0 := by
  unfold Phase.counts Lock.weight
  rw [Finset.card_filter]
  conv_rhs => rw [← Finset.sum_filter]
  symm
  apply Finset.sum_subtype
  simp

def siteOnes (v : Loc n → ZMod 2) (i : Turn.Tilt.Idx n) : ℕ :=
  ∑ j : Loc n, if j.1 = i then (if v j ≠ 0 then 1 else 0) else 0

theorem counts_put (x : X n) (y : Y n) (i : Turn.Tilt.Idx n) :
    Phase.counts (rowIdx hc s) (arrange hc s x) i + Phase.counts (srcIdx hc s) (readY hc s y) i =
      siteOnes (put hc s (x,y)) i := by
  rw [counts_sum,counts_sum,siteOnes,← Fintype.sum_subtype_add_sum_subtype (mask s),add_comm]
  congr 1
  · refine Fintype.sum_equiv (orderY hc s) _ _ fun j => ?_
    simp only [srcIdx,readY,put,dif_pos (orderY hc s j).property]
    rfl
  · refine Fintype.sum_equiv (order hc s) _ _ fun j => ?_
    simp only [rowIdx,arrange,put,dif_neg (order hc s j).property]
    rfl

def keepSites (v : Loc n → ZMod 2) :=
  (∑ i, A.both.bits 7 (siteOnes v i)) ≤ (1751094634902610286585738907025864166875238455229606102503090773530313116593873835672710794290146402*n-A.gain)*A.L

theorem keep_put (x : X n) (y : Y n) :
    A.keep (rowIdx hc s) (srcIdx hc s) (arrange hc s x) (readY hc s y) ↔
      keepSites A (put hc s (x,y)) := by
  simp only [Phase.Income.keep, Phase.sumCost, Phase.Income.pair, counts_put, keepSites,
    show 7*(250156376414658612369391272432266309553605493604229443214727253361473302370553405096101542041449486*n) = 1751094634902610286585738907025864166875238455229606102503090773530313116593873835672710794290146402*n by omega]

theorem keep_move (x : X n) (y : Y n) :
    let w := move hc s t a (x,y)
    A.keep (rowIdx hc t) (srcIdx hc t) (arrange hc t w.1) (readY hc t w.2) ↔
      A.keep (rowIdx hc s) (srcIdx hc s) (arrange hc s x) (readY hc s y) := by
  let e : Equiv.Perm (Loc n) := ⟨shift a,shift (-a),by intro z; simp [shift],by intro z; simp [shift]⟩
  have he (i : Turn.Tilt.Idx n) : siteOnes (put hc t (move hc s t a (x,y))) i = siteOnes (put hc s (x,y)) i := by
    unfold siteOnes
    refine Fintype.sum_equiv e _ _ fun j => ?_
    rw [move,put_get]
    rfl
  simp only [keep_put, Prod.mk.eta, keepSites, he]

theorem card_keepSites (hL : 0 < A.L) (code : Phase.Encodes A.both A.L A.R 7) :
    card {v // keepSites A v} ≤ 2^(1751094634902610286585738907025864166875238455229606102503090773530313116593873835672710794290146402*n-A.gain) := by
  let e : Fin (1751094634902610286585738907025864166875238455229606102503090773530313116593873835672710794290146402*n) ≃ Loc n := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, show card Pos = 7 by decide]
    omega)
  let f := fun j => (e j).1
  have seven (i : Turn.Tilt.Idx n) : Phase.size f i = 7 := by
    rw [Phase.size,Fintype.card_subtype,Finset.card_filter]
    change (∑ j, if (e j).1 = i then 1 else 0 : ℕ) = 7
    rw [Equiv.sum_comp e (fun z => if z.1 = i then 1 else 0 : Loc n → ℕ), Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp [show card Pos = 7 by decide]
  have cost (v : Loc n → ZMod 2) : Phase.toll f A.both.bits (v ∘ e) =
      ∑ i, A.both.bits 7 (siteOnes v i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [seven, counts_sum, siteOnes]
    exact congrArg (A.both.bits 7) (Fintype.sum_equiv e _ _ fun _ => rfl)
  have bound := (Phase.counted Phase.product_mass (U := 0) (V := 0) (cap := 0)
    (R := A.R) f A.both (fun i => by rw [seven]; exact code) hL).2 (1751094634902610286585738907025864166875238455229606102503090773530313116593873835672710794290146402*n-A.gain)
  refine le_trans (Fintype.card_le_of_injective (fun v => ⟨v.val ∘ e, by
    rw [cost]; exact v.property⟩) ?_) bound
  intro v w h
  apply Subtype.ext
  funext z
  obtain ⟨j,rfl⟩ := e.surjective z
  exact congrFun (congrArg Subtype.val h) j

private theorem put_injective : Function.Injective (put hc s) := by
  intro v w h
  apply Prod.ext
  · apply (addrZ hc s).injective
    funext j
    simpa only [put,dif_neg j.property] using congrFun h j.val
  · apply (addrY hc s).injective
    funext j
    simpa only [put,dif_pos j.property] using congrFun h j.val

theorem card_keep (hL : 0 < A.L) (code : Phase.Encodes A.both A.L A.R 7) :
    card {w : Word n // A.keep (rowIdx hc s) (srcIdx hc s)
      (arrange hc s w.1) (readY hc s w.2)} ≤ 2^(1751094634902610286585738907025864166875238455229606102503090773530313116593873835672710794290146402*n-A.gain) := by
  refine le_trans (Fintype.card_le_of_injective (fun w => ⟨put hc s w.val,
    (keep_put hc s A w.val.1 w.val.2).mp w.property⟩) ?_) (card_keepSites A hL code)
  exact fun _ _ h => Subtype.ext (put_injective hc s (congrArg Subtype.val h))

theorem card_keep_raw (hL : 0 < A.L) (code : Phase.Encodes A.both A.L A.R 7) :
    card {w : Word n // A.keep (rowIdx hc s) (srcIdx hc s)
      w.1 (readY hc s w.2)} ≤ 2^(1751094634902610286585738907025864166875238455229606102503090773530313116593873835672710794290146402*n-A.gain) := by
  refine le_trans (Fintype.card_le_of_surjective
    (fun w => ⟨(arrange hc s w.val.1,w.val.2), w.property⟩) ?_) (card_keep hc s A hL code)
  rintro ⟨⟨x,y⟩,h⟩
  obtain ⟨z,rfl⟩ := arrange_surj hc s x
  exact ⟨⟨(z,y),h⟩,rfl⟩

end Boost.Shell
