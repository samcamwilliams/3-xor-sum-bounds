/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Bundle

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell
open Joint Offset Tensor

variable {I A A' : Type} [AddCommGroup A] [AddCommGroup A'] {k : ℕ}
  {n s : I → ℕ} {e : I → Val}

private def regroup (q : A' ≃+ Wrd A k) (s : ℕ) : Wrd A (k*s) ≃+ Wrd A' s where
  toFun x := q.symm ∘ bundle k s x
  invFun y := (bundle k s).symm (q ∘ y)
  left_inv x := by
    apply (bundle k s).injective
    rw [Equiv.apply_symm_apply]
    funext i
    exact q.apply_symm_apply _
  right_inv y := by
    dsimp only
    rw [Equiv.apply_symm_apply]
    funext i
    exact q.symm_apply_apply _
  map_add' x y := by
    funext i
    exact map_add q.symm (bundle k s x i) (bundle k s y i)

variable [Fintype A] [Fintype A']

private theorem fast_regroup (q : A' ≃+ Wrd A k) (hk : 0 < k)
    (hs : Short n s) (fs : FastN n e s) {x : ∀ i, Wrd A (k*s i)} (fx : FastV n e x) :
    FastV n e (fun i => regroup q (s i) (x i)) :=
  FastV.map hs fs (fast_bundle hk hs fs fx) q.symm

private theorem fast_expand (q : A' ≃+ Wrd A k) (hk : 0 < k)
    (hs : Short n s) (fs : FastN n e s) {x : ∀ i, Wrd A' (s i)} (fx : FastV n e x) :
    FastV n e (fun i => (regroup q (s i)).symm (x i)) :=
  fast_unbundle hk hs fs (FastV.map hs fs fx q)

variable {G E C G' E' C' : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup C]
  [AddCommGroup G'] [AddCommGroup E'] [AddCommGroup C']
  (g : G' ≃+ Wrd G k) (u : E' ≃+ Wrd E k) (v : C' ≃+ Wrd C k)

private def convertJob {s : ℕ} (D : Job G' E' C' s) : Job G E C (k*s) where
  f x a := (regroup v s).symm (D.f (regroup g s x) (regroup u s a))
  g y a := (regroup v s).symm (D.g (regroup g s y) (regroup u s a))
  wf x a := D.wf (regroup g s x) (regroup u s a)
  wg y a := D.wg (regroup g s y) (regroup u s a)
  tag z := (regroup v s).symm (D.tag (regroup g s z))

private def convertJobs {s : ℕ} (D : Jobs G' E' C' s) : Jobs G E C (k*s) :=
  fun t => convertJob g u v (D (regroup u s t))

variable [Fintype G] [Fintype E] [Fintype C] [Fintype G'] [Fintype E'] [Fintype C']

omit [Fintype G] [Fintype G'] [Fintype C] [Fintype C'] in
private theorem convert_count {s : ℕ} (D : Job G' E' C' s) (x y : Wrd G (k*s)) :
    (convertJob g u v D).count x y = D.count (regroup g s x) (regroup g s y) := by
  unfold Job.count
  refine Fintype.sum_equiv (regroup u s).toEquiv _ _ fun a => ?_
  simp only [convertJob, map_add (regroup g s),
    ← map_add (regroup v s).symm, (regroup v s).symm.injective.eq_iff]
  rfl

private theorem convert_ok (hk : 0 < k) (hs : Short n s) (fs : FastN n e s)
    {D : ∀ i, Job G' E' C' (s i)} (h : JobOK n e D) :
    JobOK n e (fun i => convertJob g u v (D i)) := by
  constructor
  · intro J p d x a he hx ha
    have fp : FastN (n ∘ p) d (s ∘ p) := pullFast p he fs
    exact fast_expand v hk (hs.comp p) fp (h.f p _ _ he
      (fast_regroup g hk (hs.comp p) fp hx) (fast_regroup u hk (hs.comp p) fp ha))
  · intro J p d x a he hx ha
    have fp : FastN (n ∘ p) d (s ∘ p) := pullFast p he fs
    exact fast_expand v hk (hs.comp p) fp (h.g p _ _ he
      (fast_regroup g hk (hs.comp p) fp hx) (fast_regroup u hk (hs.comp p) fp ha))
  · intro J p d x a he hx ha
    have fp : FastN (n ∘ p) d (s ∘ p) := pullFast p he fs
    exact h.wf p _ _ he (fast_regroup g hk (hs.comp p) fp hx) (fast_regroup u hk (hs.comp p) fp ha)
  · intro J p d x a he hx ha
    have fp : FastN (n ∘ p) d (s ∘ p) := pullFast p he fs
    exact h.wg p _ _ he (fast_regroup g hk (hs.comp p) fp hx) (fast_regroup u hk (hs.comp p) fp ha)
  · intro J p d x he hx
    have fp : FastN (n ∘ p) d (s ∘ p) := pullFast p he fs
    exact fast_expand v hk (hs.comp p) fp (h.tag p _ he (fast_regroup g hk (hs.comp p) fp hx))
  · obtain ⟨b,pb,hb⟩ := h.bound
    exact ⟨b,pb,fun i x a => hb i (regroup g _ x) (regroup u _ a)⟩

private theorem convert_jobs_ok (hk : 0 < k) (hs : Short n s) (fs : FastN n e s)
    {D : ∀ i, Jobs G' E' C' (s i)} (h : JobsOK n e D) :
    JobsOK n e (fun i => convertJobs g u v (D i)) := by
  constructor
  · intro J p d t he ht
    have fp : FastN (n ∘ p) d (s ∘ p) := pullFast p he fs
    exact convert_ok g u v hk (hs.comp p) fp (h.ok p _ he (fast_regroup u hk (hs.comp p) fp ht))
  · intro i t x a
    simp only [convertJobs, convertJob, map_zero]
    rw [h.left i]
  · intro i t y a
    simp only [convertJobs, convertJob, map_zero, map_sub]
    rw [h.right i]
  · intro i t x a
    simp only [convertJobs, convertJob, map_zero]
    exact h.wleft i _ _ _
  · intro i t y a
    simp only [convertJobs, convertJob, map_zero, map_sub]
    exact h.wright i _ _ _

theorem compress {k T b : ℕ} (hk : 0 < k) (g : G' ≃+ Wrd G k) (u : E' ≃+ Wrd E k)
    (v : C' ≃+ Wrd C k) (cost : T ≤ card E' * b) (solver : LargeOracle G E C k T) :
    JointOracle G' E' C' b := by
  intro I n s e D hs fs hD
  obtain ⟨d,cd,rd⟩ := solver (fun i => convertJobs g u v (D i)) hs fs
    (convert_jobs_ok g u v hk hs fs hD)
  refine ⟨_, (keep cd).le ?_, ?_⟩
  · intro i
    rw [← mul_pow]
    exact Nat.pow_le_pow_left cost _
  intro J p r t hd ht Y q env x y hr hx hy
  let w := p ∘ q
  have he : Fast (n ∘ w) env (e ∘ w) := pullFast q hr hd.fst
  have fw : FastN (n ∘ w) env (s ∘ w) := pullFast w he fs
  have ft : FastV (n ∘ w) env (s := s ∘ w) (fun j => t (q j)) := pullFast q hr ht
  have fx := fast_expand g hk (hs.comp w) fw hx
  have fy := fast_expand g hk (hs.comp w) fw hy
  have fa := fast_expand u hk (hs.comp w) fw ft
  have hl := (hs.comp w).mul k
  have fl := (FastN.const k).mul fw
  have fr := rd w _ (pullFast q hr hd.snd)
    (FastV.zip hl fl (FastV.zip hl fl fx fa Prod.mk) fy Prod.mk)
  apply fr.congr
  intro j
  apply congrArg Val.num
  change (convertJobs g u v (D (w j)) ((regroup u _).symm (t (q j)))).count
    ((regroup g _).symm (x j)) ((regroup g _).symm (y j)) = _
  simp only [convertJobs, convert_count, AddEquiv.apply_symm_apply]
  rfl

#print axioms compress

end Boost.Shell
