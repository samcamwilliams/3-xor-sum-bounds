/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Board

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell
open Offset Tensor
open Mid (Bits)

variable {h J : ℕ}

structure WeightsOK (L : Flag h J) (b : ℕ) {I : Type} (n s : I → ℕ) (d : I → Val) : Prop where
  coef : ∀ {K : Type} (u : K → I) {env : K → Val} (r : ∀ j, Wrd (Fin (J+1)) (s (u j))),
    Fast (n ∘ u) env (d ∘ u) → FastV (n ∘ u) env r →
    FastZ (n ∘ u) env (fun j => Shell.coef (b*s (u j)) (r j))
  value : ∀ {K : Type} (u : K → I) {env : K → Val} (x : ∀ j, Wrd (Septs h) (s (u j))),
    Fast (n ∘ u) env (d ∘ u) → FastV (n ∘ u) env x →
    FastZ (n ∘ u) env (fun j => boxFun L.C (b*s (u j)) (x j))
  live : ∀ {K : Type} (u : K → I) {env : K → Val} (x : ∀ j, Wrd (Septs h) (s (u j))),
    Fast (n ∘ u) env (d ∘ u) → FastV (n ∘ u) env x →
    FastP (n ∘ u) env (fun j => Shell.live L b (x j))

variable {I A B : Type} [Fintype A] [Fintype B] {n s : I → ℕ} {e : I → Val}
  {r : ∀ i, Wrd (Fin (J+1)) (s i)}

private theorem fast_total (hs : Short n s) (fs : FastN n e s) (fr : FastV n e r)
    (g : Fin (J+1) → ℕ) : FastN n e (fun i => ∑ j, g (r i j)) := by
  have fg := (FastV.atIdx hs.poly fr).toNat g
  apply ((Can.sum hs.poly fs (fun i j => (g (r i j) : ℤ)) fg.cast).fast hs.slow).congr
  intro i
  simp [Val.nat]

theorem fast_degree (hs : Short n s) (fs : FastN n e s) (fr : FastV n e r) :
    FastN n e (fun i => degree (r i)) := fast_total hs fs fr (fun a => J - a.val)

private theorem poly_total (hs : Short n s) (r : ∀ i, Wrd (Fin (J+1)) (s i))
    (g : Fin (J+1) → ℕ) (hg : ∀ a, g a ≤ J) : Poly n (fun i => ∑ j, g (r i j)) := by
  refine (hs.poly.mul (.const J)).mono fun i => ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hg (r i j)))

open Radix in
private theorem fast_product (hs : Short n s) (fs : FastN n e s) (f : ∀ i, Fin (s i) → ℤ)
    (body : FastZ (n ∘ Sigma.fst) (ext e s) (fun z => f z.1 z.2)) :
    FastZ n e (fun i => ∏ t, f i t) := by
  let stage (i : I) (k : ℕ) := ∏ t ∈ initial (s i) k, f i t
  suffices hp : FastZ n e (fun i => stage i (s i)) by simpa only [stage, initial_full] using hp
  refine Fast.iter (fun i t => .num (stage i t)) fs hs.slow ?_ ?_
  · simpa only [stage, initial_zero, Finset.prod_empty] using (FastZ.const (n := n) (e := e) 1)
  · have he (z : Idx s) : stage z.1 (z.2.val + 1) = f z.1 z.2 * stage z.1 z.2.val := by
      simp only [stage, initial_succ, Finset.prod_insert (initial_notMem _)]
    simp_rw [he]
    exact FastZ.mul (Fast.comp (Can.fst _ _) body) (Can.snd _ _)

private theorem tab_sum (hs : Short n s) (fs : FastN n e s) [Nonempty B]
    (F : ∀ i, Wrd A (s i) → Wrd B (s i) → ℤ)
    (body : ∀ {K : Type} (u : K → I) {env : K → Val}
      (x : ∀ j, Wrd A (s (u j))) (y : ∀ j, Wrd B (s (u j))),
      Fast (n ∘ u) env (e ∘ u) → FastV (n ∘ u) env x → FastV (n ∘ u) env y →
      FastZ (n ∘ u) env (fun j => F (u j) (x j) (y j))) :
    Can n e (fun i => card A ^ s i * card B ^ s i)
      (fun i => tabZ (fun x => ∑ y, F i x y)) := by
  let len (i : I) := card A ^ s i
  let x (z : Idx len) := Radix.all (A := A) (s z.1) z.2
  have hx : FastV (n ∘ Sigma.fst) (ext e len) x :=
    Radix.all_fast (hs.comp Sigma.fst) (Fast.extend fs len) FastN.idx
  refine Can.tabBound (b := fun i => card B ^ s i) (hs.pow (card A))
    (FastN.pow (.const _) fs hs.slow) (fun i j => .num (∑ y, F i (Radix.all (s i) j) y))
    (fun _ => pow_pos Fintype.card_pos _) ?_
  let m (z : Idx len) := card B ^ s z.1
  let y (w : Idx m) := Radix.all (A := B) (s w.1.1) w.2
  have hy : FastV ((n ∘ Sigma.fst) ∘ Sigma.fst) (ext (ext e len) m) y :=
    Radix.all_fast ((hs.comp Sigma.fst).comp Sigma.fst) (Fast.extend (Fast.extend fs len) m) FastN.idx
  have fw := body (fun w : Idx m => w.1.1) (fun w => x w.1) y
    (Fast.fst (Can.fst ..)) (Fast.extend hx m) hy
  apply (Can.sum ((hs.pow (card B)).comp Sigma.fst)
    (Fast.extend (FastN.pow (.const (card B)) fs hs.slow) len)
    (fun z j => F z.1 (x z) (Radix.all (s z.1) j)) fw).congr
  intro z
  exact congrArg Val.num (Equiv.sum_comp (Radix.all (s z.1)) (F z.1 (x z)))

private theorem coef_tab (J b : ℕ) (hs : Short n s) (fs : FastN n e s) :
    Can n e (fun i => card (Fin (J+1)) ^ s i * card (Fin (J+1)) ^ s i)
      (fun i => tabZ (coef (J := J) (s := s i) (b*s i))) := by
  unfold coef
  apply tab_sum hs fs
  intro K u env r q he fr fq
  have hs' := hs.comp u
  have fs' : FastN (n ∘ u) env (s ∘ u) := pullFast u he fs
  have fc : FastN (n ∘ u) env (fun j => cut (q j)) :=
    fast_total hs' fs' fq (fun a => J - a.val - 1)
  have pc : Poly (n ∘ u) (fun j => cut (q j)) :=
    poly_total hs' q (fun a => J - a.val - 1) (by intros; omega)
  have pd : Poly (n ∘ u) (fun j => degree (q j)) :=
    poly_total hs' q (fun a => J - a.val) (by intros; omega)
  have test := (fc.lt ((FastN.const b).mul fs') pc (hs'.mul b).poly).or
    ((fast_degree hs' fs' fq).eq (.const 0) pd (.const 0))
  refine test.iteZ (fast_product hs' fs' (fun j t => step (q j t) (r j t)) ?_) (.const 0)
  exact ((FastV.atIdx hs'.poly fq).zip (FastV.atIdx hs'.poly fr) Prod.mk).toInt
    (fun a => step a.1 a.2)

private theorem value_tab (L : Flag h J) (b : ℕ) (hs : Short n s) (fs : FastN n e s)
    (ft : Fast n e (fun i => tabZ (coef (J := J) (s := s i) (b*s i)))) :
    Can n e (fun i => card (Septs h) ^ s i * card (Fin (J+1)) ^ s i)
      (fun i => tabZ (boxFun (s := s i) L.C (b*s i))) := by
  let _ : DecidableEq (Septs h) := Classical.typeDecidableEq _
  unfold boxFun
  apply tab_sum hs fs
  intro K u env x r he fx fr
  have hs' := hs.comp u
  have fs' : FastN (n ∘ u) env (s ∘ u) := pullFast u he fs
  have fc := tabZ_get (f := fun j => coef (s := s (u j)) (J := J) (b*s (u j)))
    hs' fs' (pullFast u he ft) fr
  refine fc.mul (fast_product hs' fs' (fun j t => if x j t ∈ L.C (r j t) then 1 else 0) ?_)
  exact ((FastV.atIdx hs'.poly fx).zip (FastV.atIdx hs'.poly fr) Prod.mk).toInt
    (fun a => if a.1 ∈ L.C a.2 then 1 else 0)

private theorem product_bound {k : ℕ} (f : Fin k → ℤ) (hf : ∀ j, (f j).natAbs ≤ 1) :
    (∏ j, f j).natAbs ≤ 1 := by
  suffices ∀ S : Finset (Fin k), (∏ j ∈ S, f j).natAbs ≤ 1 from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Int.natAbs_mul]
    exact Nat.mul_le_mul (hf a) ih

private theorem sum_bound {k c : ℕ} {f : Wrd (Fin (J+1)) k → ℤ}
    (hf : ∀ r, (f r).natAbs ≤ c) : (∑ r, f r).natAbs ≤ (J+1)^k * c := by
  refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_sum (fun r _ => hf r)).trans ?_)
  simp [Wrd]

private theorem box_bound (L : Flag h J) (t : ℕ) {k : ℕ} (x : Wrd (Septs h) k) :
    (boxFun L.C t x).natAbs ≤ (J+1)^k * (J+1)^k := by
  unfold boxFun
  refine sum_bound fun r => ?_
  rw [Int.natAbs_mul, ← Nat.mul_one ((J+1)^k)]
  refine Nat.mul_le_mul ?_ (product_bound _ (fun i => by split <;> simp))
  unfold coef
  rw [← Nat.mul_one ((J+1)^k)]
  refine sum_bound fun q => ?_
  split
  · refine product_bound _ fun i => ?_
    rcases step_mem (j := q i) (a := r i) with he | he | he <;> simp [he]
  · simp

theorem weights (L : Flag h J) (b : ℕ) {I : Type} {n s : I → ℕ} {e : I → Val}
    (hs : Short n s) (fs : FastN n e s) :
    ∃ d, Can n e (fun i => (7^h*(J+1)^2) ^ s i) d ∧ Fast n d e ∧ WeightsOK L b n s d := by
  let time (i : I) := (7^h*(J+1)^2) ^ s i
  let c (i : I) := tabZ (coef (J := J) (s := s i) (b*s i))
  let v (i : I) := tabZ (boxFun (s := s i) L.C (b*s i))
  let mid (i : I) := Val.pair (e i) (c i)
  let d (i : I) := Val.pair (mid i) (v i)
  have hc : Can n e time c := by
    refine (coef_tab J b hs fs).le fun i => ?_
    simp only [time, Fintype.card_fin, sq, ← mul_pow]
    exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by positivity)) _
  have fm : Fast n mid e := Can.fst ..
  have hv : Can n mid time v := by
    refine (value_tab L b hs (Fast.comp fm fs) (Can.snd ..)).le fun i => ?_
    simp only [time, Septs, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← mul_pow]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)) _
  have fd : Fast n d e := Fast.fst (Can.fst ..)
  have getV : ∀ {K : Type} (u : K → I) {env : K → Val} (x : ∀ j, Wrd (Septs h) (s (u j))),
      Fast (n ∘ u) env (d ∘ u) → FastV (n ∘ u) env x →
      FastZ (n ∘ u) env (fun j => boxFun L.C (b*s (u j)) (x j)) := by
    intro K u env x hd fx
    exact tabZ_get (f := fun j => boxFun (s := s (u j)) L.C (b*s (u j))) (hs.comp u)
      (pullFast u hd (Fast.comp fd fs)) (Fast.snd hd) fx
  refine ⟨d, serial (keep hc) (keep hv), fd, ?_, getV, ?_⟩
  · intro K u env r hd fr
    exact tabZ_get (f := fun j => coef (J := J) (s := s (u j)) (b*s (u j))) (hs.comp u)
      (pullFast u hd (Fast.comp fd fs)) (Fast.snd (Fast.fst hd)) fr
  · intro K u env x hd fx
    have fs' : FastN (n ∘ u) env (s ∘ u) := pullFast u hd (Fast.comp fd fs)
    have zero : FastV (n ∘ u) env (fun j => (0 : Wrd (Septs h) (s (u j)))) :=
      FastV.const (hs.comp u) fs' 0
    have p := (hs.comp u).pow (J+1)
    have pv : Poly (n ∘ u) (fun j => (boxFun L.C (b*s (u j)) (x j)).natAbs) :=
      (p.mul p).mono fun j => box_bound L _ (x j)
    exact (FastV.eq (hs.comp u) fs' fx zero).not.and
      ((getV u x hd fx).eq (.const 0) pv (.const 0)).not

end Boost.Shell
