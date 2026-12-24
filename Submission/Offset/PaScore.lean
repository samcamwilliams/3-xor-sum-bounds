/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.PaBasic
import Submission.Boost.ScorePost

noncomputable section
open scoped Classical
open Finset ThreeSum.TernaryPairedTensor ThreeSum.TernaryPairedPotential
namespace Boost.Offset

namespace PaScore
open Boost.Score

variable {n d j p u w s : ℕ} [NeZero p] (T : Trial n d) (H : Rows p ((u+w)*s) d) (G : Rows p j d)
  (q : Request p n (u*s))

def mixed (k : Fin (count d)) : ℤ :=
  channel T H G q (weight true T.L k) (weight false T.R k)

omit [NeZero p] in
theorem tensor_eq (a b c z : Fin d) :
    tensor (fun r : ↥(records T H G q) => T.L r.val.1) (fun r => T.R r.val.2) a b c z =
      mixed T H G q (key a b c z) := by
  unfold tensor mixed channel
  rw [← sum_coe_sort (records T H G q)]
  apply sum_congr rfl
  intro r _
  simp only [weight_left,weight_right,mul_assoc]

theorem expansion (m : ℕ) :
    (potential T H G m : ℤ) = ∑ q ∈ requests p (u*s) T, expand m (mixed T H G q) := by
  unfold potential
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro q _
  rw [Nat.cast_sum]
  have he := full_potential_tensor_expansion (m := m)
    (fun r : ↥(records T H G q) => T.L r.val.1) (fun r => T.R r.val.2)
  simp only [tensor_eq] at he
  exact he

theorem post_fast {p u w : ℕ} [NeZero p] (m : ℕ)
    {I : Type} {n d j s : I → ℕ} {e : I → Val} (T : ∀ i, Trial (n i) (d i))
    (H : ∀ i, Rows p ((u+w)*s i) (d i)) (G : ∀ i, Rows p (j i) (d i)) (ht : Ready n d e T) :
    FastZ (n ∘ Sigma.fst) (fun a : ReqIdx p (fun i => u*s i) T =>
      .pair (ext e n ⟨a.1,a.2.val.1⟩) (answers (T a.1) (H a.1) (G a.1) a.2.val
        (weight true (T a.1).L) (weight false (T a.1).R)))
      (fun a => expand m (mixed (T a.1) (H a.1) (G a.1) a.2.val)) := by
  let proj : ReqIdx p (fun i => u*s i) T → I := Sigma.fst
  let env (a : ReqIdx p (fun i => u*s i) T) := Val.pair (ext e n ⟨a.1,a.2.val.1⟩)
    (answers (T a.1) (H a.1) (G a.1) a.2.val (weight true (T a.1).L) (weight false (T a.1).R))
  have he : Fast (n ∘ proj) env (e ∘ proj) := Fast.comp (Can.fst _ _) (Can.fst _ _)
  have fd : FastN (n ∘ proj) env (d ∘ proj) := Fast.comp he (Fast.pull ht.width proj)
  exact expand_fast m (ht.short.slow.comp proj) fd
    (fun a => mixed (T a.1) (H a.1) (G a.1) a.2.val) (Can.snd _ _)

end PaScore

variable {p g m u w c : ℕ} [Fact p.Prime] {P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
  {I : Type} {n d j s t : I → ℕ} {e : I → Val}

theorem score_ok (m : ℕ) (h : BatchOK p g u w c P)
    (T : ∀ i, Trial (n i) (d i)) (H : ∀ i, Rows p ((u+w)*s i) (d i))
    (G : ∀ i, Rows p (j i) (d i))
    (ht : Ready n d e T) (hh : MatrixOK n d e (fun i => (u+w)*s i) H) (hg : MatrixOK n d e j G)
    (ss : Short n s) (fs : FastN n e s) (hj : ∀ i, j i ≤ c*s i)
    (hp : ∀ i, P (n i) (d i) ((u+w)*s i) (s i) (t i))
    (hr : ∀ i, Regular (T i) p g) (hu : ∀ i, Unique (T i) (H i)) :
    Poly n (fun i => potential (T i) (H i) (G i) m) ∧
    Can n e t (fun i => .nat (potential (T i) (H i) (G i) m)) := by
  have hs := h (len := fun i => Score.count (d i)) T H G
    (fun i => Score.weight true (T i).L) (fun i => Score.weight false (T i).R)
    (fun i q => Score.expand m (PaScore.mixed (T i) (H i) (G i) q)) ht hh hg ss fs hj hp hr hu
    (Score.count_slow ht.short.slow) (Score.count_fast ht.width)
    (Score.weights ht.short.poly ht.width ht.left true)
    (Score.weights ht.short.poly ht.width ht.right false) (PaScore.post_fast m T H G ht)
  constructor
  · have len := (Poly.self n).mul ((ss.mul u).pow p)
    have count := len.mul (((ss.mul w).pow p).pow m)
    exact ((count.mul (ht.short.poly.pow (2*m))).mul
      (.const (((2*m).factorial*g^(2*m))^2))).mono
      (fun i => potential_initial _ _ _ m g (hr i).1 (hu i))
  · exact hs.congr fun i => congrArg Val.num (PaScore.expansion (T i) (H i) (G i) m).symm

end Boost.Offset
