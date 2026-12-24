/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Paint.Core

noncomputable section
open scoped Classical
namespace Boost.Paint
open Joint Offset Tensor

set_option synthInstance.maxSize 1024
variable {G E U C I : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C]

omit [AddCommGroup C] in
private theorem film_match {m : ℕ} (D : Jobs G E (U × C) m) (T : Tint G E U m)
    (x y : Wrd G m) (a v : Wrd E m) :
    red D T x a - ask D T (x+y) v = blue D T y (a-v) ↔
      fst ((D 0).f x a) + fst ((D 0).g y (a-v)) = fst ((D v).tag (x+y)) := by
  have h : join x a + join y (-(a-v)) = join (x+y) v := by
    funext j
    change (x j + y j, a j + -(a j - v j)) = (x j + y j, v j)
    rw [← sub_eq_add_neg, sub_sub_cancel]
  unfold red ask blue Tint.atPt
  rw [sub_eq_iff_eq_add, neg_add_eq_sub, eq_sub_iff_add_eq, add_add_add_comm,
    ← add_assoc (T.lin _), ← map_add, h, add_left_inj]

private theorem film_pair {m : ℕ} (a b c : Wrd (U × C) m) :
    a + b = c ↔ fst a + fst b = fst c ∧ snd a + snd b = snd c := by
  constructor
  · intro h
    exact ⟨congrArg fst h, congrArg snd h⟩
  · rintro ⟨hf,hs⟩
    funext j
    exact Prod.ext (congrFun hf j) (congrFun hs j)

variable [Fintype G] [Fintype E] [Fintype U] [Fintype C]
  {n s : I → ℕ} {env : I → Val} {D : ∀ i, Jobs G E (U × C) (s i)}

theorem film_count (hd : JobsOK n env D) (T : ∀ i, Tint G E U (s i)) (i : I)
    (x y : Wrd G (s i)) (v : Wrd E (s i)) :
    (film (D i) (T i) (join v (ask (D i) (T i) (x+y) v))).count x y =
      (D i v).count x y := by
  let splitWord : Wrd E (s i) × Wrd U (s i) ≃ Wrd (E × U) (s i) :=
    ⟨fun p => join p.1 p.2, fun w => (fst w, snd w), fun _ => rfl, fun _ => rfl⟩
  unfold Job.count
  rw [← Equiv.sum_comp splitWord, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (red (D i) (T i) x a)]
  · rw [hd.left i v x a, hd.right i v y a, hd.wleft i v x a, hd.wright i v y a]
    let F := (D i 0).f x a
    let H := (D i 0).g y (a-v)
    let Z := (D i v).tag (x+y)
    change (if snd F + snd H = snd Z then
      (if red (D i) (T i) x a = red (D i) (T i) x a then (D i 0).wf x a else 0) *
      (if red (D i) (T i) x a - ask (D i) (T i) (x+y) v = blue (D i) (T i) y (a-v)
       then (D i 0).wg y (a-v) else 0) else 0) = _
    simp only [film_match, film_pair, F, H, Z, if_true]
    by_cases hu : fst ((D i 0).f x a) + fst ((D i 0).g y (a-v)) = fst ((D i v).tag (x+y)) <;>
      simp [hu]
  · intro u _ hu
    have hn : snd (splitWord (a,u)) ≠ red (D i) (T i) x (fst (splitWord (a,u))) := hu
    simp only [film, if_neg hn, zero_mul, ite_self]
  · simp

omit [AddCommGroup C] in
set_option maxHeartbeats 1200000 in
theorem film_ok {T : ∀ i, Tint G E U (s i)} (hs : Short n s) (fs : FastN n env s)
    (hd : JobsOK n env D) (ht : TintOK n s env T) :
    JobsOK n env (fun i => film (D i) (T i)) := by
  constructor
  · intro J p r v he hv
    have sp := hs.comp p
    have fp : FastN (n ∘ p) r (s ∘ p) := pullFast p he fs
    have job := hd.ok p (fun _ => 0) he (FastV.const sp fp (0 : E))
    have tagJob := hd.ok p (fun j => fst (v j)) he (FastV.map sp fp hv Prod.fst)
    constructor
    · intro Y q d x a hr hx ha
      have sq := sp.comp q
      have fq : FastN (n ∘ p ∘ q) d (s ∘ p ∘ q) := pullFast q hr fp
      exact FastV.map sq fq (job.f q x (fun j => fst (a j)) hr hx
        (FastV.map sq fq ha Prod.fst)) Prod.snd
    · intro Y q d y a hr hy ha
      have sq := sp.comp q
      have fq : FastN (n ∘ p ∘ q) d (s ∘ p ∘ q) := pullFast q hr fp
      have hb := FastV.sub sq fq ha (y := fun j => v (q j)) (pullFast q hr hv)
      exact FastV.map sq fq (job.g q y (fun j => fst (a j - v (q j))) hr hy
        (FastV.map sq fq hb Prod.fst)) Prod.snd
    · intro Y q d x a hr hx ha
      have sq := sp.comp q
      have fq : FastN (n ∘ p ∘ q) d (s ∘ p ∘ q) := pullFast q hr fp
      have fa := FastV.map sq fq ha Prod.fst
      have ff : FastV (n ∘ p ∘ q) d (fun j => (D (p (q j)) 0).f (x j) (fst (a j))) :=
        job.f q x _ hr hx fa
      have fl := ht.lin (p ∘ q) (fun j => join (x j) (fst (a j))) (pullFast q hr he)
        (FastV.zip sq fq hx fa Prod.mk)
      have fr := FastV.add sq fq (FastV.map sq fq ff Prod.fst) fl
      exact (FastV.eq sq fq (FastV.map sq fq ha Prod.snd) fr).iteZ
        (job.wf q x _ hr hx fa) (FastZ.const 0)
    · intro Y q d y a hr hy ha
      have sq := sp.comp q
      have fq : FastN (n ∘ p ∘ q) d (s ∘ p ∘ q) := pullFast q hr fp
      have hb := FastV.sub sq fq ha (y := fun j => v (q j)) (pullFast q hr hv)
      have fa := FastV.map sq fq hb Prod.fst
      have fg : FastV (n ∘ p ∘ q) d (fun j => (D (p (q j)) 0).g (y j) (fst (a j - v (q j)))) :=
        job.g q y _ hr hy fa
      have fl := ht.lin (p ∘ q) (fun j => join (y j) (-fst (a j - v (q j)))) (pullFast q hr he)
        (FastV.zip sq fq hy (FastV.map sq fq fa Neg.neg) Prod.mk)
      have fb : FastV (n ∘ p ∘ q) d (fun j => (T (p (q j))).bias) :=
        pullFast (p ∘ q) (pullFast q hr he) ht.bias
      have fu := FastV.map sq fq (FastV.add sq fq (FastV.map sq fq fg Prod.fst)
        (FastV.add sq fq fl fb)) Neg.neg
      exact (FastV.eq sq fq (FastV.map sq fq hb Prod.snd) fu).iteZ
        (job.wg q y _ hr hy fa) (FastZ.const 0)
    · intro Y q d z hr hz
      have fq : FastN (n ∘ p ∘ q) d (s ∘ p ∘ q) := pullFast q hr fp
      exact FastV.map (sp.comp q) fq (tagJob.tag q z hr hz) Prod.snd
    · obtain ⟨bound,poly,hb⟩ := job.bound
      refine ⟨bound,poly,?_⟩
      intro j x a
      simp only [film]
      constructor
      · split
        · exact (hb j x (fst a)).1
        · simp
      · split
        · exact (hb j x (fst (a-v j))).2
        · simp
  · intros; rfl
  · intros; simp only [film, sub_zero]
  · intros; rfl
  · intros; simp only [film, sub_zero]

#print axioms film_count
#print axioms film_ok

end Boost.Paint
