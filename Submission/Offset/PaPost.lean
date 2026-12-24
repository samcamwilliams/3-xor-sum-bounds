/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.PaBasic
import Submission.Boost.DetectChannels

noncomputable section
open scoped Classical
open Finset Boost.Detect
namespace Boost.Offset.PaDetect

variable {I : Type} {p u w : ℕ}

def recMode {n d : ℕ} (T : Trial n d) (r : Record n) : ℤ := T.l r.1 + T.r r.2

theorem moment_channels {n d j s : ℕ} (T : Trial n d) (H : Rows p ((u+w)*s) d) (G : Rows p j d)
    (q : Request p n (u*s)) (k : ℕ) :
    (∑ r ∈ records T H G q, recMode T r ^ k) =
      ∑ t ∈ range (k+1), channel T H G q (fun a => T.l a ^ t) (fun b => T.r b ^ (k-t)) *
        (k.choose t : ℤ) := by
  simp only [recMode, add_pow, channel, sum_mul]
  rw [sum_comm]

theorem records_poly {n d j s : I → ℕ} (T : ∀ i, Trial (n i) (d i))
    (H : ∀ i, Rows p ((u+w)*s i) (d i))
    (G : ∀ i, Rows p (j i) (d i)) (q : ∀ i, Request p (n i) (u*s i)) :
    Poly n (fun i => (records (T i) (H i) (G i) (q i)).card) := by
  apply ((Poly.self n).mul (Poly.self n)).mono
  intro i
  simpa [Record, Fintype.card_fun] using card_le_univ (records (T i) (H i) (G i) (q i))

theorem channel_poly {n d j s : I → ℕ} (T : ∀ i, Trial (n i) (d i))
    (H : ∀ i, Rows p ((u+w)*s i) (d i))
    (G : ∀ i, Rows p (j i) (d i)) (q : ∀ i, Request p (n i) (u*s i))
    (pl : Poly (n ∘ Sigma.fst) (fun z : Idx n => ((T z.1).l z.2).natAbs))
    (pr : Poly (n ∘ Sigma.fst) (fun z : Idx n => ((T z.1).r z.2).natAbs)) (a b : ℕ) :
    Poly n (fun i => (channel (T i) (H i) (G i) (q i)
      (fun x => (T i).l x ^ a) (fun y => (T i).r y ^ b)).natAbs) := by
  obtain ⟨kl,hl⟩ := pl.pow a
  obtain ⟨kr,hr⟩ := pr.pow b
  have pn := (Poly.self n).add (.const 2)
  apply ((records_poly T H G q).mul ((pn.pow kl).mul (pn.pow kr))).mono
  intro i
  unfold channel
  refine (Int.natAbs_sum_le _ _).trans ?_
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun r _ => ?_
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
  exact Nat.mul_le_mul (hl ⟨i,r.1⟩) (hr ⟨i,r.2⟩)

def post {n d j s : ℕ} (T : Trial n d) (H : Rows p ((u+w)*s) d) (G : Rows p j d) (q : Request p n (u*s)) : ℤ :=
  if T.u q.1 ∈ support T H G q then 1 else 0

def data {n d j s : ℕ} (K : ℕ) (T : Trial n d) (H : Rows p ((u+w)*s) d) (G : Rows p j d) (q : Request p n (u*s)) : Val :=
  answers T H G q (powers K Prod.fst T.l) (powers K Prod.snd T.r)

variable {n d j s : I → ℕ} {e : I → Val}

theorem channel_read (T : ∀ i, Trial (n i) (d i)) (H : ∀ i, Rows p ((u+w)*s i) (d i))
    (G : ∀ i, Rows p (j i) (d i))
    (q : ∀ i, Request p (n i) (u*s i)) (K : ℕ)
    (h : Fast n e (fun i => data K (T i) (H i) (G i) (q i))) (a b : ℕ) (ha : a ≤ 2*K) (hb : b ≤ 2*K) :
    FastZ n e (fun i => channel (T i) (H i) (G i) (q i)
      (fun x => (T i).l x ^ a) (fun y => (T i).r y ^ b)) := by
  let c : Axes K := (⟨a, Nat.lt_succ_of_le ha⟩, ⟨b, Nat.lt_succ_of_le hb⟩)
  let ix : Fin (width K) := (Fintype.equivFin (Axes K)) c
  let entry (i : I) (t : Fin (width K)) := Val.num (channel (T i) (H i) (G i) (q i)
    (powers K Prod.fst (T i).l t) (powers K Prod.snd (T i).r t))
  have hx := Fast.get (len := fun _ => width K) (f := entry) h (fun _ => ix)
    (FastN.const ix.val) (Poly.const (width K))
  apply hx.congr
  intro i
  dsimp only [entry, ix]
  rw [powers_at, powers_at]

theorem post_eval (T : ∀ i, Trial (n i) (d i)) (H : ∀ i, Rows p ((u+w)*s i) (d i))
    (G : ∀ i, Rows p (j i) (d i))
    (q : ∀ i, Request p (n i) (u*s i)) (K : ℕ)
    (pl : Poly (n ∘ Sigma.fst) (fun z : Idx n => ((T z.1).l z.2).natAbs))
    (pr : Poly (n ∘ Sigma.fst) (fun z : Idx n => ((T z.1).r z.2).natAbs))
    (ht : Value n e (fun i => (T i).u (q i).1))
    (h : Fast n e (fun i => data K (T i) (H i) (G i) (q i)))
    (hs : ∀ i, (support (T i) (H i) (G i) (q i)).card ≤ K) :
    FastZ n e (fun i => post (T i) (H i) (G i) (q i)) := by
  have hf : FastP n e (fun i => (T i).u (q i).1 ∈ support (T i) (H i) (G i) (q i)) := by
    refine membership_fast (fun i => records (T i) (H i) (G i) (q i))
      (fun i => recMode (T i)) _ K ht hs ?_
    intro k hk
    simp_rw [moment_channels]
    apply Value.sum
    intro t htr
    have htk := mem_range.mp htr
    exact (Value.mul ⟨channel_read T H G q K h t (k-t) (by omega) (by omega),
      channel_poly T H G q pl pr t (k-t)⟩ (Value.const _))
  apply hf.congr
  intro i
  by_cases hm : (T i).u (q i).1 ∈ support (T i) (H i) (G i) (q i) <;> simp [post, hm]

theorem post_fast [NeZero p] (T : ∀ i, Trial (n i) (d i)) (H : ∀ i, Rows p ((u+w)*s i) (d i))
    (G : ∀ i, Rows p (j i) (d i))
    (K : ℕ) (hr : Ready n d e T)
    (hs : ∀ i q, q ∈ requests p (u*s i) (T i) → (support (T i) (H i) (G i) q).card ≤ K) :
    FastZ (n ∘ Sigma.fst) (fun a : ReqIdx p (fun i => u*s i) T =>
      .pair (ext e n ⟨a.1,a.2.val.1⟩) (data K (T a.1) (H a.1) (G a.1) a.2.val))
      (fun a => post (T a.1) (H a.1) (G a.1) a.2.val) := by
  let proj : ReqIdx p (fun i => u*s i) T → I := Sigma.fst
  let ix (a : ReqIdx p (fun i => u*s i) T) : Idx n := ⟨a.1,a.2.val.1⟩
  let v (z : Idx (n ∘ proj)) : Idx n := ⟨proj z.1,z.2⟩
  refine post_eval (n := n ∘ proj) (d := d ∘ proj) (j := j ∘ proj) (s := s ∘ proj) (fun a => T (proj a))
    (fun a => H (proj a)) (fun a => G (proj a)) (fun a => a.2.val) K
    (hr.left.poly.comp v) (hr.right.poly.comp v) ?_ (Can.snd _ _)
    (fun a => hs _ _ a.2.property)
  exact ⟨Fast.comp (Can.fst _ _) (Fast.pull hr.target.mode ix), hr.target.poly.comp ix⟩

end Boost.Offset.PaDetect
