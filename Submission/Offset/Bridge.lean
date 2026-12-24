/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.BridgeLoop

noncomputable section
open scoped Classical
open Finset
namespace Boost.Offset
namespace Bridge

variable {p a b : ℕ} [NeZero p] {I : Type} {n d s t : I → ℕ} {e env : I → Val}
    {T : ∀ i, Trial (n i) (d i)}

theorem finish (F : ∀ i, Request p (n i) ((a+b)*s i) → Val)
    (post : ∀ i, Request p (n i) ((a+b)*s i) → ℤ)
    (he : Fast n env e) (hr : Readable n env (T := T) F)
    (ht : Ready n d e T) (hs : Short n s) (fs : FastN n e s)
    (hc : ∀ i, n i * p ^ ((a+b)*s i) ≤ t i)
    (hp : FastZ (n ∘ Sigma.fst) (fun z : ReqIdx p (fun i => (a+b)*s i) T =>
      .pair (ext e n ⟨z.1,z.2.val.1⟩) (F z.1 z.2.val)) (fun z => post z.1 z.2.val)) :
    Can n env t (fun i => .num (∑ q ∈ requests p ((a+b)*s i) (T i), post i q)) := by
  let x i := (a+b)*s i
  let m i := Fintype.card (ZMod p) ^ x i
  have sx : Short n x := hs.mul _
  have fx : FastN n env x := (FastN.const _).mul (Fast.comp he fs)
  have pm : Poly n m := sx.pow _
  have fm : FastN n env m := (FastN.const _).pow fx sx.slow
  have mp : ∀ i, 0 < m i := fun i => Nat.pow_pos (by rw [ZMod.card]; exact NeZero.pos p)
  let val (i : I) (r : Fin (n i)) (k : Fin (m i)) :=
    if r ∈ (T i).Us then post i (r,Radix.all (x i) k) else 0
  let v := (Sigma.fst : Idx n → I)
  let l := m ∘ v
  let w := (Sigma.fst : Idx l → Idx n)
  let init := ext (ext env n) l
  have orig : Fast (n ∘ v) (ext env n) (ext e n) := Fast.pair (Fast.extend he n) FastN.idx
  have mask : FastP (n ∘ v ∘ w) init (fun z => z.1.2 ∈ (T z.1.1).Us) :=
    Fast.extend (Fast.comp orig ht.target.mask) l
  have hval : FastZ (n ∘ v ∘ w) init (fun z => val z.1.1 z.1.2 z.2) := by
    apply Can.cond mask
    · let J := {z : Idx l // z.1.2 ∈ (T z.1.1).Us}
      let u := fun z : J => z.val.1.1
      let aux := fun z : J => init z.val
      let q : ∀ z : J, Request p (n (u z)) (x (u z)) := fun z =>
        (z.val.1.2, Radix.all (x (u z)) z.val.2)
      let idx : J → ReqIdx p x T := fun z => ⟨u z,⟨q z,mem_requests.mpr z.property⟩⟩
      have base : Fast (n ∘ u) aux (env ∘ u) := Fast.fst (Can.fst _ _)
      have fi : FastN (n ∘ u) aux (fun z => (q z).1.val) := Fast.snd (Can.fst _ _)
      have fv : FastV (n ∘ u) aux (fun z => (q z).2) := Radix.all_fast (sx.comp u)
        (Tensor.pullFast u base fx) (k := fun z => z.val.2) (Can.snd _ _)
      have fa := hr u q base fi fv (fun z => z.property)
      have feed := Fast.pair (Fast.pair (Tensor.pullFast u base he) fi) fa
      apply (Fast.comp feed (Fast.pull hp idx)).congr
      intro z
      change Val.num (post (u z) (q z)) = _
      simp only [val,if_pos z.property,q,u]
    · apply (Can.const 0).congr
      intro z
      simp only [val,if_neg z.property]
  have inner : Can (n ∘ v) (ext env n) l (fun z => .num (∑ k, val z.1 z.2 k)) :=
    Can.sum (pm.comp v) (Fast.extend fm n) (fun z => val z.1 z.2) hval
  have outer : Can n env t (fun i => .num (∑ r, ∑ k, val i r k)) :=
    (Can.sumBound (Poly.self n) Can.size (fun i r => ∑ k, val i r k) mp inner).le fun i => by
      simpa only [m,x,ZMod.card] using hc i
  apply outer.congr
  intro i
  apply congrArg Val.num
  rw [requests,sum_filter,Fintype.sum_prod_type]
  exact sum_congr rfl fun r _ => (Radix.all (A := ZMod p) (x i)).sum_comp
    (fun y => if r ∈ (T i).Us then post i (r,y) else 0)

end Bridge

theorem batch_ok (p g u₁ u₂ w c b : ℕ) [Fact p.Prime] (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (hsafe : ∀ n d s t, P n d ((u₁+u₂+w)*s) s t →
      n ≤ b^s ∧ p^(w*s)*b^s ≤ t ∧ n*p^((u₁+u₂)*s) ≤ t)
    (hb : 0 < b) (h : Oracle ((Fin u₁ → ZMod p) × (Fin u₂ → ZMod p))
      (Fin w → ZMod p) (Fin c → ZMod p) b) : BatchOK p g (u₁+u₂) w c P := by
  intro I n d j s t len e T H G f r post ht hh hg hs fs hj hp _ hu sl fl ff fr hpost
  have safe := fun i => hsafe _ _ _ _ (hp i)
  obtain ⟨env,ce,he,hr⟩ := Bridge.many (t := t) h hb ht hh hg hs fs hu hj
    (fun i => (safe i).1) (fun i => (safe i).2.1) sl fl ff fr
  exact Tensor.serial ce (Bridge.finish _ post he hr ht hs fs (fun i => (safe i).2.2) hpost)

#print axioms batch_ok

end Boost.Offset
