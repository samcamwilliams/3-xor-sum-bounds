/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.PaPost
import Submission.Offset.PaSupport

noncomputable section
open scoped Classical
open Finset
namespace Boost.Offset

namespace PaDetect
variable {p u w : ℕ} [NeZero p]

def total {n d j s : ℕ} (T : Trial n d) (H : Rows p ((u+w)*s) d) (G : Rows p j d) : ℤ :=
  ∑ q ∈ requests p (u*s) T, post T H G q

theorem total_pos {n d j s : ℕ} (T : Trial n d) (H : Rows p ((u+w)*s) d) (G : Rows p j d) (ht : T.Sound) :
    0 < total T H G ↔ T.yes := by
  constructor
  · intro hp
    by_contra hn
    have hz : total T H G = 0 := by
      apply sum_eq_zero
      intro q hq
      apply if_neg
      intro hs
      obtain ⟨r,hr,he⟩ := mem_image.mp hs
      have hm := mem_records.mp hr
      exact hn ⟨r.1, hm.1, r.2, hm.2.1, q.1, mem_requests.mp hq, he⟩
    exact hp.ne' hz
  · rintro ⟨a,ha,b,hb,c,hc,he⟩
    let q : Request p n (u*s) := (c,pref (hash H (T.L a)))
    have hq : q ∈ requests p (u*s) T := mem_requests.mpr hc
    have hr : (a,b) ∈ records T H G q := by
      refine mem_records.mpr ⟨ha,hb,rfl,?_,?_⟩
      · exact (hash_add H _ _).symm.trans (congrArg (hash H) (ht a ha b hb c hc he))
      · exact (hash_add G _ _).symm.trans (congrArg (hash G) (ht a ha b hb c hc he))
    have hs : T.u q.1 ∈ support T H G q := mem_image.mpr ⟨(a,b),hr,he⟩
    exact sum_pos' (fun q _ => by unfold post; split <;> norm_num) ⟨q,hq,by simp [post,hs]⟩

variable {I : Type} {n d j s : I → ℕ}

theorem total_poly (T : ∀ i, Trial (n i) (d i)) (H : ∀ i, Rows p ((u+w)*s i) (d i))
    (G : ∀ i, Rows p (j i) (d i))
    (hs : Short n s) : Poly n (fun i => (total (T i) (H i) (G i)).natAbs) := by
  apply ((Poly.self n).mul ((hs.mul u).pow p)).mono
  intro i
  let r := requests p (u*s i) (T i)
  calc
    _ ≤ ∑ q ∈ r, (post (T i) (H i) (G i) q).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _q ∈ r, 1 := sum_le_sum (fun q _ => by unfold post; split <;> simp)
    _ = r.card := by simp
    _ ≤ _ := requests_card p _ _

theorem output_fast (T : ∀ i, Trial (n i) (d i)) (H : ∀ i, Rows p ((u+w)*s i) (d i))
    (G : ∀ i, Rows p (j i) (d i))
    (hs : Short n s) (ht : ∀ i, (T i).Sound) :
    Fast n (fun i => .num (total (T i) (H i) (G i))) (fun i => (T i).out) := by
  have h : FastZ n (fun i => .num (total (T i) (H i) (G i)))
      (fun i => total (T i) (H i) (G i)) := Can.id
  apply ((FastZ.const 0).lt h (.const 0) (total_poly T H G hs)).congr
  intro i
  by_cases hy : (T i).yes <;> simp [Trial.out, total_pos _ _ _ (ht i), hy]

end PaDetect

open Boost.Detect PaDetect in
theorem detect_ok {p g u w c : ℕ} [Fact p.Prime] {P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {I : Type} {n d j s t : I → ℕ} {e : I → Val} (m : ℕ) (h : BatchOK p g u w c P)
    (T : ∀ i, Trial (n i) (d i)) (H : ∀ i, Rows p ((u+w)*s i) (d i))
    (G : ∀ i, Rows p (j i) (d i))
    (ht : Ready n d e T) (hh : MatrixOK n d e (fun i => (u+w)*s i) H) (hg : MatrixOK n d e j G)
    (ss : Short n s) (fs : FastN n e s) (hj : ∀ i, j i ≤ c*s i)
    (hp : ∀ i, P (n i) (d i) ((u+w)*s i) (s i) (t i))
    (hr : ∀ i, Regular (T i) p g) (hu : ∀ i, Unique (T i) (H i))
    (hz : ∀ i, potential (T i) (H i) (G i) m = 0) :
    Can n e t (fun i => (T i).out) := by
  let K := 2*p^m
  have hs := fun i => support_cap (T i) (H i) (G i) m (hu i) (hr i).2.1 (hr i).2.2.1 (hz i)
  have hb : Can n e t (fun i => .num (total (T i) (H i) (G i))) :=
    h (len := fun _ => width K) T H G
      (fun i => powers K Prod.fst (T i).l) (fun i => powers K Prod.snd (T i).r)
      (fun i => post (T i) (H i) (G i)) ht hh hg ss fs hj hp hr hu
      (Slow.const _) (FastN.const _)
      (powers_ok K Prod.fst _ ht.left.mode ht.left.poly)
      (powers_ok K Prod.snd _ ht.right.mode ht.right.poly)
      (post_fast T H G K ht hs)
  exact (hb.comp (output_fast T H G ss (fun i => (hr i).2.2.2.1))).le (by simp)

end Boost.Offset
