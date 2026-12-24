/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Phase.Budget
import Submission.Lock.Choose

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Phase
open Mid (Bits)
open Joint (Vec)
open Lock

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

structure Space (p n a b h r U V extra : ℕ) : Prop where
  main : (a+b)*(Nat.log 2 p+1)+(h+20)+6*r ≤ U
  inv : a*(Nat.log 2 p+1)+(h+20)+6*r ≤ V
  high : extra+(a+b)*(Nat.log 2 p+1)+4 ≤ h*r
  fit : r ≤ n

structure Income (m f n : ℕ) where
  row : Code
  src : Code
  both : Code
  L : ℕ
  R : ℕ
  U : ℕ
  U' : ℕ
  V : ℕ
  cap : ℕ
  top : ℕ
  lim : ℕ
  drop : ℕ
  gain : ℕ

variable {m n f p a b c h r k U V extra : ℕ}

def Income.pair (A : Income m f n) : PairCost := fun _ _ i j => A.both.bits 7 (i+j)

def Income.pass (A : Income m f n) (Y : Fin f → Fin n) (y : Bits f) :=
  toll Y A.src.bits y ≤ (f-A.drop)*A.L

def Income.keep (A : Income m f n) (X : Fin m → Fin n) (Y : Fin f → Fin n) (x : Bits m) (y : Bits f) :=
  sumCost X Y A.pair x y ≤ (7*n-A.gain)*A.L

structure Rich (A : Income m f n) (p a b c h r : ℕ) : Prop where
  pos : 0 < A.L
  large : 2^(h+20)*(A.R+1)^2 ≤ n
  safe : A.drop ≤ f
  fits : A.gain ≤ 7*n
  cost : Encodes A.both A.L A.R 7
  pay : A.top+6*r*A.R ≤ (f-A.drop)*A.L
  total : A.lim+12*r*A.R ≤ (7*n-A.gain)*A.L
  x : Space p n a b h r A.U A.V 0
  y : Space p n a c h r A.U' A.V m

structure Fits (A : Income m f n) (X : Fin m → Fin n) (Y : Fin f → Fin n) : Prop where
  xs : Function.Surjective X
  ys : Function.Surjective Y
  xl : ∀ i, size X i ≤ 6
  yl : ∀ i, size Y i ≤ 6
  sum : ∀ i, size X i+size Y i = 7
  row : Room X A.row A.L A.R A.U A.V A.cap
  src : Room Y A.src A.L A.R A.U' A.V A.top
  lim : (∑ i, joint A.row.law A.src.law A.pair (size X i) (size Y i)) + n ≤ (A.lim:ℚ)

structure Lemmas : Prop where
  massive : ProductMass
  tight : Tight
  pair : TightPair
  counted : Counted
  close : Close
  typical : Typical
  weighted : Weighted
  shortened : Shortened
  wide : Wide

private theorem sameCard {A : Type} {h₁ h₂ : Fintype A} : @card A h₁ = @card A h₂ :=
  congrArg (@card _) (Subsingleton.elim _ _)

private theorem column (p j : ℕ) : p^j ≤ 2^(j*(Nat.log 2 p+1)) := by
  rw [mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two p).le _

variable [Fact p.Prime]

private theorem amount {Z : Type} [Fintype Z] (hc : card Z ≤ 2^extra) (pk : Space p n a b h r U V extra) :
    card Z * card (Vec p a × Vec p b) * 16 ≤ 2^(h*r) := by
  simp only [Fintype.card_prod,Vec,Fintype.card_fun,ZMod.card,Fintype.card_fin,← pow_add]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc (column p (a+b)))) ?_
  rw [← pow_add,show 16=2^4 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) pk.high

private theorem ready_aux {M S Z : Type} [Fintype M] [Fintype S] (lem : Lemmas) (hp : 7 ≤ p)
    (idx : M → S) (w : (M → ZMod 2) → ℚ) (ok : Z → (M → ZMod 2) → Prop)
    (hw : Sufficient idx w (U-6*r) (V-6*r)) (ho : Masked w h ok) (pk : Space p n a b h r U V extra)
    (sm : ∀ i, card {j // idx j = i} ≤ 6) :
    card {l : (S → Vec p a) × (M → Vec p b) // ¬Ready idx b h ok l.1 l.2} * 16 ≤
      card ((S → Vec p a) × (M → Vec p b)) := by
  refine lem.weighted hp idx w ok hw ho sm ?_ ?_
  · refine le_trans (Nat.mul_le_mul_right _ (column p (a+b))) ?_
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (Nat.le_sub_of_add_le pk.main)
  · refine le_trans (Nat.mul_le_mul_right _ (column p a)) ?_
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (Nat.le_sub_of_add_le pk.inv)

private theorem transport {D : Type} {P : D → Prop} {i i' : Fintype D}
    {j j' : Fintype {x // P x}} (h : @card _ j * 16 ≤ @card _ i) : @card _ j' * 16 ≤ @card _ i' := by
  rw [@sameCard _ j' j,@sameCard _ i' i]; exact h

set_option maxHeartbeats 400000 in
theorem misses_aux {Z : Type} [Fintype Z] (lem : Lemmas) (hp : 7 ≤ p)
    (idx : Fin m → Fin n) (w : Bits m → ℚ) (ok : Z → Bits m → Prop)
    (hs : Function.Surjective idx) (hh : ∀ i, size idx i ≤ 6) (hc : card Z ≤ 2^extra)
    (hw : Sufficient idx w U V) (ho : Masked w h ok) (pk : Space p n a b h r U V extra) :
    ∀ q : Fin n → Prop, card {i // ¬q i} = r →
    card {L : Fin n → Vec p a // ¬Hits b r idx w ok L} * 8 ≤ card (Fin n → Vec p a) := by
  intro q hr
  have small : ∀ i, card {j // idx j = i} ≤ 6 := fun i => le_trans (le_of_eq sameCard) (hh i)
  have ready := lem.shortened idx q w ok (sameCard.trans hr) small hw ho
  refine lem.wide idx q w ok hr small hs (amount hc pk) ?_
  refine transport (ready_aux lem hp _ _ _ ready.1 ready.2 pk ?_)
  intro i
  exact le_trans (le_of_eq sameCard) ((pullSize idx q i).trans_le (hh i.val))

theorem misses {Z : Type} [Fintype Z] (lem : Lemmas) (hp : 7 ≤ p)
    (idx : Fin m → Fin n) (w : Bits m → ℚ) (ok : Z → Bits m → Prop)
    (hs : Function.Surjective idx) (hh : ∀ i, size idx i ≤ 6) (hc : card Z ≤ 2^extra)
    (hw : Sufficient idx w U V) (ho : Masked w h ok) (pk : Space p n a b h r U V extra) :
    card {L : Fin n → Vec p a // ¬Hits b r idx w ok L} * 8 ≤ card (Fin n → Vec p a) := by
  obtain ⟨s,_,hs'⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := n-r) (by simp)
  refine misses_aux lem hp idx w ok hs hh hc hw ho pk (fun i => i ∈ s) ?_
  rw [Fintype.card_subtype_compl,Fintype.card_fin,← Nat.sub_sub_self pk.fit]
  exact congrArg (n-·) (sameCard.trans ((Fintype.card_coe s).trans hs'))

theorem offer {I : Type} [Fintype I] (lem : Lemmas) (hp : 7 ≤ p)
    (A : Income m f n) (X : I → Fin m → Fin n) (Y : I → Fin f → Fin n)
    (fits : ∀ i, Fits A (X i) (Y i)) (rich : Rich A p a b c h r) (ht : p^k * 2 ≤ card I) :
    ∃ (L : Fin n → Vec p a) (lab : Vec p k ↪ I) (T : I → Fin m → Vec p b) (D : I → Fin f → Vec p c),
      ∀ z u, ∃ x : Bits m, (tally L (X (lab z)) x,tally (T (lab z)) id x) = u ∧
      ∀ v, ∃ y : Bits f, (tally L (Y (lab z)) y,tally (D (lab z)) id y) = v ∧
        A.pass (Y (lab z)) y ∧ A.keep (X (lab z)) (Y (lab z)) x y := by
  have limit (i : I) : ∀ t j l, j ≤ size (X i) t → l ≤ size (Y i) t →
      A.pair (size (X i) t) (size (Y i) t) j l ≤ A.R := by
    intro t j l hj hl
    exact rich.cost.max _ ((Nat.add_le_add hj hl).trans_eq ((fits i).sum t))
  choose wx wy hx hy pay masks using fun i =>
    lem.typical lem.massive lem.tight lem.pair lem.counted (X i) (Y i) _ _ _ rich.pos rich.large
      (fits i).row (fits i).src (limit i) (fits i).lim
  let row (_ : Unit) (_ : Bits m) := True
  let ok (i : I) (x : {x // 0 < wx i x}) (y : Bits f) := sumCost (X i) (Y i) A.pair x.val y ≤ A.lim
  obtain ⟨L,tag,meet⟩ := extract (Z := Vec p k)
    (fun i => Hits b r (X i) (wx i) row) (fun i => Hits c r (Y i) (wy i) (ok i))
    (by simpa [Vec,ZMod.card] using ht)
    (fun i => misses lem hp (X i) (wx i) row (fits i).xs (fits i).xl (by simp) (hx i)
      (by intro j; simp [row]) rich.x)
    (fun i => misses lem hp (Y i) (wy i) (ok i) (fits i).ys (fits i).yl
      ((Fintype.card_subtype_le _).trans_eq (Mid.FrameBuild.bits_card _)) (hy i) (masks i) rich.y)
  choose T hT using fun z => (meet z).1
  choose D hD using fun z => (meet z).2
  refine ⟨L,tag,Function.extend tag T 0,Function.extend tag D 0,?_⟩
  intro z u
  rw [tag.injective.extend_apply,tag.injective.extend_apply]
  obtain ⟨x,zx,hx0,_,hdx,eq⟩ := hT z () u
  refine ⟨zx,eq,?_⟩
  intro v
  obtain ⟨y,zy,hy0,hok,hdy,eq⟩ := hD z ⟨x,hx0⟩ v
  have cnt := lem.close (Y (tag z)) (X (tag z)) A.src.bits (fun _ _ i j => A.both.bits 7 (j+i))
    y zy x zx (fun i => ((fits _).src.code i).max)
    (fun i j l hj hl => limit _ i l j hl hj) hdy hdx
  refine ⟨zy,eq,(cnt.1.trans (Nat.add_le_add_right (pay _ _ hy0) _)).trans rich.pay,?_⟩
  exact (cnt.2.trans (Nat.add_le_add_right hok _)).trans rich.total

end Boost.Phase
