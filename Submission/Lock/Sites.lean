/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Lock.Choose
import Submission.Paint.Core
import Submission.Shell.Board
import Submission.Shell.Dual
import Submission.Pocket.Digits
import Submission.Tilt.Bounds
import Submission.Turn.Orbits

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell
open Lock Turn Turn.Tilt Pocket Pocket.Placement
open Mid (Bits)
open Joint (Vec)
open Mid.FrameBuild (bits_card)
open Wheel.Sites (Site)

set_option maxHeartbeats 3000000

variable {n : ℕ} (hc : Valid) (s t : Form n) (a : Shifts n)

def orderY : Fin (630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) ≃ {x // mask s x} :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,card_mask hc])

def readY (y : Y n) : Y n := fun i => addrY hc s y (orderY hc s i)

theorem readY_surj : Function.Surjective (readY hc s) := by
  intro z
  refine ⟨(addrY hc s).symm (z ∘ (orderY hc s).symm), ?_⟩
  funext i; simp [readY]

def knownY (y : Y n) : Y n := fun i =>
  let x := shift (-a) (orderY hc s i).val
  if hx : mask t x then addrY hc t y ⟨x,hx⟩ else 0

theorem partitionY (x : X n) (y : Y n) (i : Fin (630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n)) :
    let v := readY hc s y
    let l := readY hc s (trim hc s t a y)
    let r := knownY hc s t a (move hc s t a (x,y)).2
    (v i = l i ∧ r i = 0) ∨ (v i = r i ∧ l i = 0) := by
  simp only [readY,knownY,trim,blend,Equiv.apply_symm_apply]
  by_cases h : mask t (shift (-a) (orderY hc s i).val)
  · right
    simp only [if_pos h,dif_pos h,move,Turn.Tilt.get,Equiv.apply_symm_apply,
      show ∀ z, shift a (shift (-a) z) = z by intro z; simp [shift],put,
      dif_pos (orderY hc s i).property]
    exact ⟨trivial,rfl⟩
  · left; simp [h]


def rowIdx (j : Fin (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n)) := (order hc s j).val.1
def srcIdx (j : Fin (630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n)) := (orderY hc s j).val.1

theorem rowIdx_surj : Function.Surjective (rowIdx hc s) := by
  intro i
  have ex : ∃ k : Pos, ¬ mask s (i,k) := by
    by_contra! he
    have h := hc (flag s.1 i) (s.2 i)
    unfold mask at he
    simp only [he, if_true,Finset.sum_const, Finset.card_univ,show card Pos = 7 by decide, smul_eq_mul,mul_one] at h
    have bad : ∀ b : Fin 4, 7 ≠ (![1,2,3,4] b : ℕ) := by decide
    exact bad _ h
  obtain ⟨k,hk⟩ := ex
  exact ⟨(order hc s).symm ⟨(i,k),hk⟩, by simp [rowIdx]⟩

theorem srcIdx_surj : Function.Surjective (srcIdx hc s) := by
  intro i
  have ex : ∃ k : Pos, mask s (i,k) := by
    by_contra! he
    have h := hc (flag s.1 i) (s.2 i)
    unfold mask at he
    simp only [he, if_false, Finset.sum_const_zero] at h
    have bad : ∀ b : Fin 4, 0 ≠ (![1,2,3,4] b : ℕ) := by decide
    exact bad _ h
  obtain ⟨k,hk⟩ := ex
  exact ⟨(orderY hc s).symm ⟨(i,k),hk⟩, by simp [srcIdx]⟩

variable {p b : ℕ} [Fact p.Prime] (L : Tilt.Idx n → Vec p b)

theorem tallies (z : X n) (y : Y n) :
    tally L (rowIdx hc s) (arrange hc s z) + tally L (srcIdx hc s) (readY hc s y) =
      ∑ i : Loc n, if put hc s (z,y) i = 0 then 0 else L i.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (mask s),add_comm]
  unfold tally
  rw [← Equiv.sum_comp (orderY hc s) (fun i : {x // mask s x} => if put hc s (z,y) i.val = 0 then 0 else L i.val.1),
    ← Equiv.sum_comp (order hc s) (fun i : {x // ¬mask s x} => if put hc s (z,y) i.val = 0 then 0 else L i.val.1)]
  simp only [put,readY,srcIdx,arrange,rowIdx,dif_pos (orderY hc s _).property,dif_neg (order hc s _).property]
  rfl

theorem invariant (z : X n) (y : Y n) :
    let w := move hc s t a (z,y)
    tally L (rowIdx hc t) (arrange hc t w.1) + tally L (srcIdx hc t) (readY hc t w.2) =
      tally L (rowIdx hc s) (arrange hc s z) + tally L (srcIdx hc s) (readY hc s y) := by
  let e : Loc n ≃ Loc n := ⟨shift a,shift (-a),by intro x; simp [shift],by intro x; simp [shift]⟩
  dsimp only
  rw [tallies,tallies,← Equiv.sum_comp e (fun i : Loc n => if put hc s (z,y) i = 0 then 0 else L i.1)]
  simp only [Prod.mk.eta,move,put_get]
  rfl

end Boost.Shell
