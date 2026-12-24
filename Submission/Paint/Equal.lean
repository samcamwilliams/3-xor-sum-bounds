/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Paint.Core

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Paint
open Joint Offset Tensor Shell Turn Pocket Strip
open Mid (Bits)

set_option synthInstance.maxSize 1024
variable {G E C : Type} [AddCommGroup G] [AddCommGroup E]
  {f d h t o s J b p a l j : ℕ} [Fact p.Prime]

private def suffixVec {n : ℕ} (j : ℕ) (v : Vec p n) : Vec p (n-j) :=
  fun i => v ⟨j+i.val, by omega⟩

private theorem vec_ext {n : ℕ} {u v : Vec p n}
    (h₁ : Strip.front j u = Strip.front j v) (h₂ : suffixVec j u = suffixVec j v) : u = v := by
  funext i
  by_cases hi : i.val < j
  · simpa [Strip.front,i.isLt] using congrFun h₁ ⟨i.val,hi⟩
  · have eq := congrFun h₂ ⟨i.val-j,by omega⟩
    simpa [suffixVec,Nat.add_sub_of_le (le_of_not_gt hi)] using eq

omit [Fact p.Prime] in
private theorem unpack_injective {u v : Blocks p l s}
    (eq : Packing.unpack u = Packing.unpack v) : u = v := by
  simpa only [Packing.pack_unpack] using congrArg (Bridge.pack (w := l) (s := s)) eq

private theorem addr_injective (A : (G × E) ≃+ Vec p a) {x y : Wrd (G × E) s}
    (eq : addr A x = addr A y) : x = y := by
  have he : Packing.unpack (A ∘ x) = Packing.unpack (A ∘ y) := by
    funext i
    simpa [addr] using congrFun eq i.castSucc
  funext i
  exact A.injective (congrFun (unpack_injective he) i)

omit [AddCommGroup G] [AddCommGroup E] in
private theorem recover (D : Jobs G E (Vec p l × C) s)
    {r r' : Wrd (G × E × Vec p l) s} (hs : site r = site r') (hr : req D r = req D r') :
    r = r' := by
  have hg : fst r = fst r' := congrArg (fst (V := E)) hs
  have he : fst (snd r) = fst (snd r') := congrArg (snd (A := G)) hs
  unfold req at hr
  rw [hg,he] at hr
  have hu := sub_left_inj.mp hr
  funext i
  exact Prod.ext (congrFun hg i) (Prod.ext (congrFun he i) (congrFun hu i))

variable (B : Board G (E × Vec p l) f d h t o) (K : G × E × Vec p l → RBits f d)
  {L : Flag h J}

private def revOff (x : Off L b s) : Off L b s := by
  refine ⟨-x.val, neg_ne_zero.mpr x.property.1, ?_⟩
  have mem (r) (a : Septs h) : -a ∈ L.C r ↔ a ∈ L.C r := by
    simpa only [zero_sub,sub_zero] using ((L.eq r 0 a).symm.trans
      (Eq.comm.trans (L.eq r a 0)))
  have eq : boxFun L.C (b*s) (-x.val) = boxFun L.C (b*s) x.val := by
    unfold boxFun
    refine Finset.sum_congr rfl fun r _ => congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
    simp only [Pi.neg_apply, mem]; congr 1
  rw [eq]; exact x.property.2

private def reverseKey (x : Tests B K L b s) : Keys B L b s :=
  ⟨revOff x.1, fun i => ((after B K x i).1,(x.2.1.val i).2), by
    intro i
    refine Finset.mem_image.mpr ⟨after B K x i, Finset.mem_univ _, ?_⟩
    simp only [after, revOff, Pi.neg_apply, ← B.rotor.add, neg_add_cancel, B.rotor.zero]⟩

private theorem tests_ext {x y : Tests B K L b s} (hk : reverseKey B K x = reverseKey B K y)
    (hw : x.2.2 = y.2.2) (hr : arrival B x.2.1.val = arrival B y.2.1.val) : x = y := by
  refine Prod.ext (Subtype.ext (neg_injective (congrArg (fun k : Keys B L b s => k.1.val) hk))) (Prod.ext (Subtype.ext ?_) hw)
  funext i
  refine Prod.ext ?_ (congrArg (fun k : Keys B L b s => (k.2.val i).2) hk)
  exact (x.2.1.property i).trans ((congrArg K (congrFun hr i)).trans (y.2.1.property i).symm)

variable [Fintype E]

theorem same_bound (B : Board G (E × Vec p l) f d h t o) [Roster B] (K : G × E × Vec p l → RBits f d)
    (L : Flag h J) (b : ℕ) (A : (G × E) ≃+ Vec p a) (D : Jobs G E (Vec p l × C) s)
    (M : Rows p j (a*s+1)) (hj : j ≤ l*s) :
    p^j * (contest B K L b A D).same M ≤ card (Keys B L b s) * (card E)^s * p^(l*s) := by
  let Q := contest B K L b A D
  let X := {x : Trials B K L b s // Q.valid M x ∧ Q.first x = Q.second x}
  let encode : X → (Keys B L b s × Wrd E s) × Vec p (l*s-j) := fun x =>
    ((reverseKey B K x.val.val,x.val.val.2.2),suffixVec j (Q.goal x.val))
  have inj : Function.Injective encode := by
    intro x y eq
    have hk : reverseKey B K x.val.val = reverseKey B K y.val.val := congrArg (fun z => z.1.1) eq
    have h₁ : Q.first x.val = Q.first y.val :=
      x.property.2.trans ((congrArg (fun z : Keys B L b s => addr A (site (arrival B z.2.val))) hk).trans y.property.2.symm)
    have hg : Q.goal x.val = Q.goal y.val := by
      refine vec_ext (j := j) ?_ (congrArg Prod.snd eq)
      exact x.property.1.1.symm.trans ((congrArg (push M) h₁).trans y.property.1.1)
    exact Subtype.ext (Subtype.ext (tests_ext B K hk (congrArg (fun z => z.1.2) eq)
      (recover D (addr_injective A h₁) (unpack_injective hg))))
  have hc : Q.same M ≤ card (Keys B L b s) * (card E)^s * p^(l*s-j) := by
    have bound := Fintype.card_le_of_injective encode inj
    simp only [Fintype.card_prod,Wrd,Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card] at bound
    exact bound
  refine (Nat.mul_le_mul_left (p^j) hc).trans_eq ?_
  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hj]

#print axioms same_bound

end Boost.Paint
