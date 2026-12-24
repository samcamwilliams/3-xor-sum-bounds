/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.ShiftMath
import Submission.Boost.TensorEval

noncomputable section
open scoped Classical
namespace Boost.Offset
open Tensor

variable {A I : Type} [Fintype A] {n s b : I → ℕ} {e : I → Val}
    {F : ∀ i, (Fin (s i) → A) → ℕ}

theorem MassOK.pull (hm : MassOK n e b F) {J : Type} (p : J → I) {d : J → Val}
    (he : Fast (n ∘ p) d (e ∘ p)) :
    MassOK (n ∘ p) d (b ∘ p) (fun j => F (p j)) := by
  intro K q f v k hd
  exact hm (p ∘ q) v k (pullFast q hd he)

namespace Shift

private theorem put_fast (hs : Short n s) (fs : FastN n e s)
    {v : ∀ i, Fin (s i) → A} (fv : FastV n e v) {j : ∀ i, Fin (s i)}
    (fj : FastN n e (fun i => (j i).val)) {q : I → Fin (Fintype.card A)}
    (fq : FastN n e (fun i => (q i).val)) : FastV n e (fun i => put (v i) (j i) (q i)) := by
  have fa : FastF n e (fun i => (Fintype.equivFin A).symm (q i)) := by
    apply fq.congr
    intro i
    simp [item, enc]
  exact fa.table (fun i a => vec (Function.update (v i) (j i) a))
    (fun a => fast_update hs fs fv fj a)

private theorem test_ok (maximize : Bool) (hs : Short n s) (fs : FastN n e s)
    (hp : Poly n (fun i => ∑ x, F i x)) (hm : MassOK n e b F)
    {v : ∀ i, Fin (s i) → A} (fv : FastV n e v) {j : ∀ i, Fin (s i)}
    (fj : FastN n e (fun i => (j i).val)) {q : I → Fin (Fintype.card A)}
    (fq : FastN n e (fun i => (q i).val)) :
    Can n e b (fun i => Search.bit (good maximize (F i) (v i) (j i) (q i))) := by
  let w (i : I) := put (v i) (j i) (q i)
  have fw : FastV n e w := put_fast hs fs fv fj fq
  have hv := hm id v (fun i => (j i).val) Can.id fv fj (fun i => (j i).isLt.le)
  have hw := hm id w (fun i => (j i).val+1) Can.id fw (fj.add (.const 1)) (fun i => (j i).isLt)
  have pv := hp.mono (fun i => mass_le (F i) (v i) (j i).val)
  have pw := hp.mono (fun i => mass_le (F i) (w i) ((j i).val+1))
  cases maximize
  · apply (Search.scaled (Fintype.card A) 1 pw pv hw hv).congr
    intro i
    simp [good, w]
  · apply (Search.scaled 1 (Fintype.card A) pv pw hv hw).congr
    intro i
    simp [good, w]

private theorem step_ok [Nonempty A] (maximize : Bool) (hs : Short n s) (fs : FastN n e s)
    (hp : Poly n (fun i => ∑ x, F i x)) (hm : MassOK n e b F) (hb : ∀ i, 0 < b i)
    {v : ∀ i, Fin (s i) → A} (fv : FastV n e v) {j : ∀ i, Fin (s i)}
    (fj : FastN n e (fun i => (j i).val)) :
    Can n e b (fun i => vec (step maximize (F i) (v i) (j i))) := by
  let len (_ : I) := Fintype.card A
  let ok (i : I) := good maximize (F i) (v i) (j i)
  let q (i : I) := Search.select Fintype.card_pos (ok i)
  have he : Fast (n ∘ Sigma.fst) (ext e len) (e ∘ Sigma.fst) := Can.fst _ _
  have choose : Can n e b (fun i => .nat (q i).val) := by
    apply Search.select_can ok (fun _ => Fintype.card_pos) (.const _) (.const _) hb
    exact test_ok (j := fun z => j z.1) (q := fun z => z.2) (v := fun z => v z.1)
      maximize (hs.comp Sigma.fst) (Fast.extend fs len) (hp.comp Sigma.fst) (hm.pull Sigma.fst he)
      (Fast.extend fv len) (Fast.extend fj len) FastN.idx
  apply Search.post (keep choose)
  exact put_fast (q := q) (j := j) (v := v) hs (Fast.comp (Can.fst _ _) fs)
    (Fast.comp (Can.fst _ _) fv) (Fast.comp (Can.fst _ _) fj) (Can.snd _ _)

end Shift

open Shift in
theorem pick_ok [Nonempty A] (maximize : Bool) (F : ∀ i, (Fin (s i) → A) → ℕ)
    (hs : Short n s) (fs : FastN n e s) (hp : Poly n (fun i => ∑ x, F i x))
    (hm : MassOK n e b F) : Can n e b (fun i => vec (pick maximize (F i))) := by
  let cost (i : I) := b i + 1
  have hm' : MassOK n e cost F := by
    intro J p d v k he fv fk hk
    exact (hm p v k he fv fk hk).le fun _ => Nat.le_succ _
  let state (i : I) (k : ℕ) := vec (walk maximize (F i) k)
  have init : Fast n e (fun i => state i 0) := by
    exact FastV.tab fs hs.slow (fun _ _ => Classical.arbitrary A) (FastF.const _)
  let env (j : Idx s) := Val.pair (ext e s j) (state j.1 j.2.val)
  have body : Can (n ∘ Sigma.fst) env (cost ∘ Sigma.fst) (fun j => state j.1 (j.2.val+1)) := by
    have he : Fast (n ∘ Sigma.fst) env (e ∘ Sigma.fst) := Fast.fst (Can.fst _ _)
    have fj : FastN (n ∘ Sigma.fst) env (fun j => j.2.val) := Fast.snd (Can.fst _ _)
    apply (step_ok (v := fun j => walk maximize (F j.1) j.2.val) (j := fun j => j.2) maximize
      (hs.comp Sigma.fst) (pullFast Sigma.fst he fs) (hp.comp Sigma.fst) (hm'.pull Sigma.fst he)
      (fun _ => Nat.succ_pos _) (Can.snd _ _) fj).congr
    intro j
    exact congrArg vec (walk_step (F j.1) maximize j.2).symm
  have loop := Can.iterBound hs.poly fs state init (b := cost) (fun _ => Nat.succ_pos _) body
  exact (loop.mono (.mul hs.slow)).mono (Within.add (f := b) (g := fun _ => 1)
    (.of_le fun _ => le_rfl) (.slow (.const 1)))

end Boost.Offset
