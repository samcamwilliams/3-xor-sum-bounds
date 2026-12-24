/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Paint.Cost

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Paint
open Joint Offset Tensor Shell Turn Pocket Strip

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000

namespace FeeBuild

variable {G E C I : Type} [AddCommGroup G] [AddCommGroup E]
  {p a l j s : ℕ} [Fact p.Prime]

def cut (j : ℕ) (x : Wrd (Vec p l) s) := front j (Packing.unpack x)

def pad (x : Vec p j) : Wrd (Vec p l) s := Bridge.pack (front (l*s) x)

theorem pad_inj (le : j ≤ l*s) : Function.Injective (pad (p := p) (j := j) (s := s) (l := l)) := by
  intro x y eq
  have h := Bridge.pack_inj eq
  funext i
  simpa [front,i.isLt] using congrFun h ⟨i.val,lt_of_lt_of_le i.isLt le⟩

theorem pad_sub (x y : Vec p j) : (pad (x-y) : Wrd (Vec p l) s) = pad x - pad y := by
  funext i k
  simp only [pad,Bridge.pack,front,Pi.sub_apply]
  split <;> simp

theorem cut_sub (x y z : Wrd (Vec p l) s) : cut j (x-(y+z)) = cut j x - (cut j y + cut j z) := by
  funext i
  simp only [cut,front,Packing.unpack,Pi.sub_apply,Pi.add_apply]
  split <;> simp

theorem test (le : j ≤ l*s) (x y z : Wrd (Vec p l) s) (m : Vec p j) :
    pad (cut j x - m) - pad (cut j y) = (pad (cut j z) : Wrd (Vec p l) s) ↔
      m = cut j (x-(y+z)) := by
  rw [← pad_sub, (pad_inj le).eq_iff, cut_sub, sub_eq_iff_eq_add, eq_sub_iff_add_eq]
  constructor <;> intro h <;> linear_combination (norm := abel) -h

abbrev Cell (G E : Type) (p l : ℕ) := G × G × E × Vec p l

variable (D : Jobs G E (Vec p l × C) s)

def left (j : ℕ) (z : Wrd (Cell G E p l) s) : ℤ :=
  if fst (snd z) = 0 ∧ snd (snd (snd z)) =
    pad (cut j (fst ((D 0).f (fst z) (fst (snd (snd z)))))) then 1 else 0

def right (j : ℕ) (z : Wrd (Cell G E p l) s) : ℤ :=
  if fst z = 0 ∧ snd (snd (snd z)) =
    pad (cut j (fst ((D 0).g (fst (snd z)) (-fst (snd (snd z)))))) then 1 else 0

def point (r : Wrd (G × E × Vec p l) s) (y : Wrd G s) (m : Vec p j) : Wrd (Cell G E p l) s :=
  join (fst r-y) (join y (join (fst (snd r)) (pad (cut j (snd (snd r)) - m))))

def embed (j : ℕ) (x : Wrd G s) (v w : Wrd E s) : Wrd (Cell G E p l) s :=
  join x (join 0 (join (v+w) (pad (cut j (fst ((D 0).f x (v+w)))))))

variable [Fintype G] [Fintype E]

theorem value (A : (G × E) ≃+ Vec p a) (M : Rows p j (a*s+1)) (le : j ≤ l*s)
    (r : Wrd (G × E × Vec p l) s) (y : Wrd G s) :
    mix (left D j) (right D j) (point r y (push M (addr A (site r)))) = (fee A D M r y : ℤ) := by
  let x := fst r-y
  let v := fst (snd r)
  let m := push M (addr A (site r))
  have inj : Function.Injective (embed D j x v) := by
    intro w w' h
    exact add_left_cancel (show v+w = v+w' from congrArg (fun z => fst (snd (snd z))) h)
  unfold mix fee
  rw [Nat.cast_sum]
  symm
  refine Fintype.sum_of_injective _ inj _ _ ?_ ?_
  · intro z hz
    unfold left right
    split
    · next hl =>
      split
      · next hr =>
        exfalso
        apply hz
        have hx : x - fst z = 0 := hr.1
        have eq := sub_eq_zero.mp hx
        refine ⟨fst (snd (snd z)) - v, ?_⟩
        unfold embed
        rw [add_sub_cancel,eq,← hl.2,← hl.1]
        rfl
      · exact mul_zero _
    · exact zero_mul _
  · intro w
    have lhs : left D j (embed D j x v w) = 1 := if_pos ⟨rfl,rfl⟩
    rw [lhs,one_mul]
    let f := fst ((D 0).f x (v+w))
    change ((if m = cut j (snd (snd r) - (f + fst ((D 0).g y w))) then 1 else 0 : ℕ) : ℤ) =
      if x-x = 0 ∧ pad (cut j (snd (snd r)) - m) - pad (cut j f) =
        (pad (cut j (fst ((D 0).g (y-0) (-(v-(v+w)))))) : Wrd (Vec p l) s) then 1 else 0
    simp only [sub_self, true_and, sub_zero, show -(v-(v+w)) = w by abel, test le]
    split <;> simp_all

variable {n len rows : I → ℕ} {e : I → Val}

theorem extend_eq {b c : ℕ} (x : Vec p j) (h : j+b = c) :
    vec (Fin.append x (0 : Vec p b)) = vec (front c x) := by
  subst c
  apply congrArg vec
  funext i
  cases i using Fin.addCases with
  | left k => rw [Fin.append_left]; simp [front,k.isLt]
  | right k => rw [Fin.append_right]; simp [front]

theorem pad_fast (hs : Short n len) (fs : FastN n e len) (hj : Short n rows) (fj : FastN n e rows)
    (le : ∀ i, rows i ≤ l*len i) {z : ∀ i, Vec p (rows i)} (fz : FastV n e z) :
    FastV n e (fun i => (pad (z i) : Wrd (Vec p l) (len i))) := by
  have mul := hs.mul l
  have sb : Short n (fun i => l*len i-rows i) := mul.mono fun _ => Nat.sub_le ..
  have fb := ((FastN.const l).mul fs).sub fj mul.poly hj.poly
  apply Bridge.fast_pack hs fs
  apply (BasisSearch.append_fast hj fj sb fb z (fun _ => 0) fz
    (FastV.const sb fb (0 : ZMod p))).congr
  intro i
  exact extend_eq _ (Nat.add_sub_of_le (le i))

theorem cut_fast (hs : Short n len) (fs : FastN n e len) (hj : Short n rows) (fj : FastN n e rows)
    (le : ∀ i, rows i ≤ l*len i) {z : ∀ i, Wrd (Vec p l) (len i)} (fz : FastV n e z) :
    FastV n e (fun i => cut (rows i) (z i)) :=
  Shell.PassBuild.front_fast (hs.mul l) hj fj le (Packing.fast_unpack hs fs fz)

end FeeBuild

open FeeBuild

theorem fee_goal : FeeGoal := by
  intro G E C I _ _ _ _ _ _ p a l cost _ n s j e A D M hc hr hs fs hd hm le
  have job : JobOK n e (fun i => D i 0) := hd.ok id (fun _ => 0) Can.id (FastV.const hs fs (0 : E))
  let f := fun i => FeeBuild.left (D i) (j i)
  let g := fun i => FeeBuild.right (D i) (j i)
  have hf : ∀ i x, (f i x).natAbs ≤ 1 := by
    intro i x
    unfold f FeeBuild.left
    split <;> simp
  have hg : ∀ i x, (g i x).natAbs ≤ 1 := by
    intro i x
    unfold g FeeBuild.right
    split <;> simp
  have cf : Can n e (fun i => cost^s i) (fun i => tabZ (f i)) := by
    refine (tabZ_ok f hs fs ?_).le fun i => Nat.pow_le_pow_left hr _
    intro J u env z he hz
    have sp := hs.comp u
    have fp : FastN (n ∘ u) env (s ∘ u) := pullFast u he fs
    have mp := hm.pull u he
    have fx := FastV.map sp fp hz Prod.fst
    have fy := FastV.map sp fp hz (fun q => q.2.1)
    have fv := FastV.map sp fp hz (fun q => q.2.2.1)
    have ft := FastV.map sp fp hz (fun q => q.2.2.2)
    have ff : FastV (n ∘ u) env (fun k => (D (u k) 0).f (fst (z k)) (fst (snd (snd (z k))))) :=
      job.f u _ _ he fx fv
    have key := cut_fast sp fp mp.short mp.len (fun k => le (u k)) (FastV.map sp fp ff Prod.fst)
    have hp := pad_fast sp fp mp.short mp.len (fun k => le (u k)) key
    exact ((FastV.eq sp fp fy (FastV.const sp fp (0 : G))).and (FastV.eq sp fp ft hp)).iteZ
      (FastZ.const 1) (FastZ.const 0)
  have cg : Can n e (fun i => cost^s i) (fun i => tabZ (g i)) := by
    refine (tabZ_ok g hs fs ?_).le fun i => Nat.pow_le_pow_left hr _
    intro J u env z he hz
    have sp := hs.comp u
    have fp : FastN (n ∘ u) env (s ∘ u) := pullFast u he fs
    have mp := hm.pull u he
    have fx := FastV.map sp fp hz Prod.fst
    have fy := FastV.map sp fp hz (fun q => q.2.1)
    have fv := FastV.map sp fp hz (fun q => -q.2.2.1)
    have ft := FastV.map sp fp hz (fun q => q.2.2.2)
    have fg : FastV (n ∘ u) env (fun k => (D (u k) 0).g (fst (snd (z k))) (-fst (snd (snd (z k))))) :=
      job.g u _ _ he fy fv
    have key := cut_fast sp fp mp.short mp.len (fun k => le (u k)) (FastV.map sp fp fg Prod.fst)
    have hp := pad_fast sp fp mp.short mp.len (fun k => le (u k)) key
    exact ((FastV.eq sp fp fx (FastV.const sp fp (0 : G))).and (FastV.eq sp fp ft hp)).iteZ
      (FastZ.const 1) (FastZ.const 0)
  refine ⟨_,keep (mix_can hc hr hs fs f g (.const 1) (.const 1) hf hg cf cg),?_⟩
  intro J u env r y back fr fy
  have he : Fast (n ∘ u) env (e ∘ u) := back.fst
  have sp := hs.comp u
  have fp : FastN (n ∘ u) env (s ∘ u) := pullFast u he fs
  have mp := hm.pull u he
  have fz := FastV.map sp fp fr Prod.fst
  have fv := FastV.map sp fp fr (fun q => q.2.1)
  have ft := FastV.map sp fp fr (fun q => q.2.2)
  have fa := addr_fast A sp fp (FastV.zip sp fp fz fv Prod.mk)
  have fm := BasisSearch.push_fast ((sp.mul a).add (.const 1))
    (((FastN.const a).mul fp).add (.const 1)) mp _ fa
  have key := cut_fast sp fp mp.short mp.len (fun k => le (u k)) ft
  have hp := pad_fast sp fp mp.short mp.len (fun k => le (u k)) (FastV.sub mp.short mp.len key fm)
  let q := fun k => point (r k) (y k) (push (M (u k)) (addr A (site (r k))))
  have fq : FastV (n ∘ u) env q := FastV.zip sp fp (FastV.sub sp fp fz fy)
    (FastV.zip sp fp fy (FastV.zip sp fp fv hp Prod.mk) Prod.mk) Prod.mk
  have read := tabZ_get sp fp (f := fun k => mix (f (u k)) (g (u k))) back.snd fq
  have bound : Poly (n ∘ u) (fun k => (mix (f (u k)) (g (u k)) (q k)).natAbs) :=
    ((sp.pow (card (Cell G E p l))).mul ((Poly.const 1).mul (.const 1))).mono fun k =>
      mix_bound _ _ _ _ _ (hf _) (hg _)
  apply (read.natAbs bound).congr
  intro k
  simp only [f,g,q,FeeBuild.value _ _ _ (le (u k)), Int.natAbs_natCast]

#print axioms fee_goal
end Boost.Paint
