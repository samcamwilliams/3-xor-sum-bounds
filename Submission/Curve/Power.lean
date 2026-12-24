/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.KronBilin
import Submission.Offset.Rank
import Submission.Offset.Words
import Mathlib.Algebra.Order.Floor.Div

noncomputable section
open scoped Classical
namespace Boost.Offset
open Tensor

def PowerCheap {A B C : Type} (T : A → B → C → ℤ) (r : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ Cheap (fun (x : Fin k → A) (y : Fin k → B) (z : Fin k → C) =>
    ∏ t, T (x t) (y t) (z t)) (r ^ k)

namespace PowerCheap

variable {A B C : Type} {k r : ℕ}

section Padding
variable {s m : ℕ}

private def pad (a : A) (x : Fin s → A) (j : ℕ) : A :=
  if h : j < s then x ⟨j,h⟩ else a

private def pack (m k : ℕ) (a : A) (x : Fin s → A) (j : Fin m) (t : Fin k) :=
  pad a x (finProdFinEquiv (j,t)).val

private def unpack (h : s ≤ m * k) (x : Fin m → Fin k → A) (i : Fin s) :=
  let u := finProdFinEquiv.symm (i.castLE h)
  x u.1 u.2

private theorem unpack_pack (h : s ≤ m * k) (a : A) (x : Fin s → A) :
    unpack h (pack m k a x) = x := by
  funext i
  simp [unpack,pack,pad,Nat.mod_add_div,i.isLt]

private def extend (h : s ≤ m * k) (a : A) (f : (Fin s → A) → ℤ) (x : Fin m → Fin k → A) : ℤ :=
  if pack m k a (unpack h x) = x then f (unpack h x) else 0

private theorem sum_extend (h : s ≤ m * k) (a : A) [Fintype A] (f : (Fin s → A) → ℤ)
    (F : (Fin m → Fin k → A) → ℤ → ℤ) (hF : ∀ x, F x 0 = 0) :
    (∑ x, F x (extend h a f x)) = ∑ x, F (pack m k a x) (f x) := by
  symm
  refine Fintype.sum_of_injective (pack m k a)
    (Function.LeftInverse.injective (unpack_pack h a)) _ _ ?_ ?_
  · intro x hx
    rw [extend,if_neg (fun he => hx ⟨_,he⟩),hF]
  · intro x
    simp only [extend,unpack_pack h,if_true]

private theorem prod_pack (h : s ≤ m * k) {T : A → B → C → ℤ}
    {a : A} {b : B} {c : C} (hw : T a b c = 1)
    (x : Fin s → A) (y : Fin s → B) (z : Fin s → C) :
    (∏ j, ∏ t, T (pack m k a x j t) (pack m k b y j t) (pack m k c z j t)) =
      ∏ i, T (x i) (y i) (z i) := by
  let F (u : Fin (m * k)) := T (pad a x u.val) (pad b y u.val) (pad c z u.val)
  calc
    _ = ∏ u : Fin m × Fin k, F (finProdFinEquiv u) := by rw [Fintype.prod_prod_type]; rfl
    _ = ∏ u, F u := Equiv.prod_comp finProdFinEquiv F
    _ = _ := by
      symm
      refine Fintype.prod_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ ?_ ?_
      · intro u hu
        have hn : ¬ u.val < s := fun hh => hu ⟨⟨u.val,hh⟩,Fin.ext rfl⟩
        simp [F,pad,hn,hw]
      · intro i
        simp [F,pad,i.isLt]

private theorem contract [Fintype A] [Fintype B] (h : s ≤ m * k) (hm : m ≤ s)
    {T : A → B → C → ℤ} {a : A} {b : B} {c : C} (hw : T a b c = 1)
    (scale : ℤ) (f : (Fin s → A) → ℤ) (g : (Fin s → B) → ℤ) (z : Fin s → C) :
    scale ^ (s - m) * (scale ^ m * ∑ x, ∑ y,
      (∏ j, ∏ t, T (x j t) (y j t) (pack m k c z j t)) *
        (extend h a f x * extend h b g y)) =
      scale ^ s * ∑ x, ∑ y, (∏ t, T (x t) (y t) (z t)) * (f x * g y) := by
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hm]
  congr 1
  rw [sum_extend h a f (fun x v => ∑ y,
    (∏ j, ∏ t, T (x j t) (y j t) (pack m k c z j t)) * (v * extend h b g y)) (by simp)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_extend h b g (fun y v =>
    (∏ j, ∏ t, T (pack m k a x j t) (y j t) (pack m k c z j t)) * (f x * v)) (by simp)]
  simp only [prod_pack h hw]

end Padding

variable {I : Type} {n s m : I → ℕ} {e : I → Val} [Fintype A]

private theorem fast_letter (x : I → Fin k → A)
    (hx : ∀ t, FastF n e (fun i => x i t)) : FastF n e x := by
  induction k with
  | zero =>
    apply (FastF.const (Fin.elim0 : Fin 0 → A)).congr
    intro i
    exact congrArg item (funext fun t => Fin.elim0 t)
  | succ k ih =>
    have tail := ih (fun i t => x i t.succ) (fun t => hx t.succ)
    apply ((hx 0).zip tail (fun a y => (Fin.cons a y : Fin (k+1) → A))).congr
    intro i
    apply congrArg item
    funext t
    cases t using Fin.cases <;> simp

private theorem fast_pad (a : A) {x : ∀ i, Fin (s i) → A} {j : I → ℕ}
    (hs : Short n s) (fs : FastN n e s) (hx : FastV n e x)
    (fj : FastN n e j) (pj : Poly n j) : FastF n e (fun i => pad a (x i) (j i)) := by
  apply Can.cond (fj.lt fs pj hs.poly)
  · let p := (Subtype.val : {i // j i < s i} → I)
    have fv : FastV (n ∘ p) (e ∘ p) (s := s ∘ p) (fun i => x (p i)) := Fast.pull hx p
    apply (fv.get (fun i => ⟨j (p i),i.property⟩) (Fast.pull fj p) (hs.poly.comp p)).congr
    intro i
    simp only [pad,dif_pos i.property,p]
  · apply (FastF.const a).congr
    intro i
    simp only [pad,dif_neg i.property]

private theorem fast_pack (k : ℕ) (a : A) {x : ∀ i, Fin (s i) → A}
    (hs : Short n s) (fs : FastN n e s) (hm : Short n m) (fm : FastN n e m)
    (hx : FastV n e x) : FastV n e (fun i => pack (m i) k a (x i)) := by
  apply FastV.tab fm hm.slow
  apply fast_letter
  intro t
  have hv : FastV (n ∘ Sigma.fst) (ext e m) (s := s ∘ Sigma.fst) (fun z => x z.1) :=
    Fast.extend hx m
  exact fast_pad a (hs.comp Sigma.fst) (Fast.extend fs m) hv
    ((FastN.const t.val).add ((FastN.const k).mul FastN.idx))
    ((Poly.const t.val).add ((Poly.const k).mul hm.poly.index))

private theorem fast_unpack (hk : 0 < k) (h : ∀ i, s i ≤ m i * k)
    {x : ∀ i, Fin (m i) → Fin k → A} (hs : Short n s) (fs : FastN n e s)
    (hm : Short n m) (hx : FastV n e x) : FastV n e (fun i => unpack (h i) (x i)) := by
  apply FastV.tab fs hs.slow
  let pos (z : Idx s) := finProdFinEquiv.symm (z.2.castLE (h z.1))
  have hv : FastV (n ∘ Sigma.fst) (ext e s) (s := m ∘ Sigma.fst) (fun z => x z.1) :=
    Fast.extend hx s
  have letter := hv.get (fun z => (pos z).1)
    (FastN.idx.div (.const k) hs.poly.index (.const k)) (hm.poly.comp Sigma.fst)
  have : NeZero k := ⟨hk.ne'⟩
  have ft : FastF (n ∘ Sigma.fst) (ext e s) (fun z => (pos z).2) := by
    apply FastF.ofNat _ (Fin.ofNat k) (FastN.idx.mod (.const k) hs.poly.index (.const k))
      (fun _ => Nat.mod_lt _ hk)
    intro z
    apply Fin.ext
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ hk)
  exact letter.zip ft (fun v t => v t)

private theorem extend_ok (hk : 0 < k) (h : ∀ i, s i ≤ m i * k)
    (a : A) (f : ∀ i, (Fin (s i) → A) → ℤ) (hs : Short n s) (fs : FastN n e s)
    (hm : Short n m) (fm : FastN n e m) (hf : Fast n e (fun i => tabZ (f i))) :
    Can n e (fun i => Fintype.card (Fin k → A) ^ m i)
      (fun i => tabZ (extend (h i) a (f i))) := by
  apply tabZ_ok _ hm fm
  intro J p d x he hx
  have fs' : FastN (n ∘ p) d (s ∘ p) := pullFast p he fs
  have fm' : FastN (n ∘ p) d (m ∘ p) := pullFast p he fm
  have fu := fast_unpack hk (fun j => h (p j)) (hs.comp p) fs' (hm.comp p) hx
  have fv := fast_pack k a (hs.comp p) fs' (hm.comp p) fm' fu
  exact (FastV.eq (hm.comp p) fm' fv hx).iteZ
    (tabZ_get (f := fun j => f (p j)) (hs.comp p) fs' (pullFast p he hf) fu) (.const 0)

private theorem block_cost (k m : ℕ) (ha : Fintype.card A ≤ r) :
    Fintype.card (Fin k → A) ^ m ≤ (r ^ k) ^ m := by
  rw [Fintype.card_fun,Fintype.card_fin]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left ha k) m

variable [Fintype B] [Fintype C] [Nonempty A] [Nonempty B] [Nonempty C]
    {T : A → B → C → ℤ}

theorem bilin (rank : PowerCheap T r) (hr : 0 < r) (hl : Fintype.card A ≤ r)
    (hy : Fintype.card B ≤ r) (hz : Fintype.card C ≤ r) (hw : ∃ x y z, T x y z = 1)
    (f : ∀ i, (Fin (s i) → A) → ℤ) (g : ∀ i, (Fin (s i) → B) → ℤ)
    (hs : Short n s) (fs : FastN n e s) (hf : Fast n e (fun i => tabZ (f i)))
    (hg : Fast n e (fun i => tabZ (g i))) :
    ∃ scale : ℕ, 0 < scale ∧ Can n e (fun i => r ^ s i)
      (fun i => tabZ (fun z : Fin (s i) → C => (scale : ℤ) ^ s i *
        ∑ x, ∑ y, (∏ t, T (x t) (y t) (z t)) * (f i x * g i y))) := by
  obtain ⟨k,hk,scale,hscale,α,β,γ,hcoeff⟩ := rank
  obtain ⟨a,b,c,hw⟩ := hw
  refine ⟨scale,hscale,?_⟩
  let m (i : I) := s i ⌈/⌉ k
  have h (i : I) : s i ≤ m i * k := by
    rw [mul_comm]
    exact (ceilDiv_le_iff_le_mul hk).mp le_rfl
  have hms (i : I) : m i ≤ s i :=
    (ceilDiv_le_iff_le_mul hk).mpr (Nat.le_mul_of_pos_left _ hk)
  have hm := hs.mono hms
  have fm : FastN n e m := by
    have plus := hs.poly.add (.const k)
    exact ((fs.add (.const k)).sub (.const 1) plus (.const 1)).div (.const k)
      (plus.mono fun _ => Nat.sub_le _ _) (.const k)
  let F (i : I) := extend (h i) a (f i)
  let G (i : I) := extend (h i) b (g i)
  let U (x : Fin k → A) (y : Fin k → B) (z : Fin k → C) := ∏ t, T (x t) (y t) (z t)
  let H (i : I) (z : Fin (m i) → Fin k → C) := (scale : ℤ) ^ m i *
    ∑ x, ∑ y, (∏ j, U (x j) (y j) (z j)) * (F i x * G i y)
  have raw : Can n e (fun i => (r ^ k) ^ m i) (fun i => tabZ (H i)) := by
    have : Nonempty (Fin (r ^ k)) := ⟨⟨0,Nat.pow_pos hr⟩⟩
    have cf := (extend_ok hk h a f hs fs hm fm hf).le fun i => block_cost k (m i) hl
    have cg := (extend_ok hk h b g hs fs hm fm hg).le fun i => block_cost k (m i) hy
    apply serial (keep (parallel cf cg))
    apply (bilin_scaled_ok α β γ scale U hcoeff F G hm (Fast.comp (Can.fst _ _) fm)
      (Fast.fst (Can.snd _ _)) (Fast.snd (Can.snd _ _))).le
    intro i
    unfold bilinCost
    rw [Fintype.card_fin]
    exact max_le (max_le (block_cost k _ hl) (block_cost k _ hy))
      (max_le (block_cost k _ hz) le_rfl)
  have bound (i : I) : (r ^ k) ^ m i ≤ r ^ k * r ^ s i := by
    rw [← pow_mul,← pow_add,mul_comm k (m i),add_comm k]
    exact Nat.pow_le_pow_right hr ((Nat.div_mul_le_self (s i + k - 1) k).trans (Nat.sub_le _ _))
  have result : Can n e (fun i => r ^ s i) (fun i => tabZ (H i)) :=
    (raw.le bound).mono (Within.mul (Slow.const (r ^ k)))
  apply serial (keep result)
  apply (tabZ_ok _ hs (Fast.comp (Can.fst _ _) fs) ?_).le fun i => Nat.pow_le_pow_left hz (s i)
  intro J p d z he fz
  have fs' : FastN (n ∘ p) d (s ∘ p) := pullFast p he.fst fs
  have fm' : FastN (n ∘ p) d (m ∘ p) := pullFast p he.fst fm
  have fp := fast_pack k c (hs.comp p) fs' (hm.comp p) fm' fz
  have ft := tabZ_get (f := fun j => H (p j)) (hm.comp p) fm' he.snd fp
  have fd := fs'.sub fm' (hs.poly.comp p) (hm.poly.comp p)
  have fd' : FastZ (n ∘ p) d (fun j => (scale : ℤ) ^ (s (p j) - m (p j))) := by
    simpa only [Nat.cast_pow,Function.comp_def] using
      (FastN.cast (FastN.pow (.const scale) fd ((hs.slow.comp p).mono fun _ => Nat.sub_le _ _)))
  apply (fd'.mul ft).congr
  intro j
  exact congrArg Val.num (contract (h (p j)) (hms (p j)) hw scale (f (p j)) (g (p j)) (z j))

end PowerCheap
end Boost.Offset
