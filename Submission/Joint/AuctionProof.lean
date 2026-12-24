/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.Auction
import Submission.Offset.Shift
import Submission.Offset.Words

noncomputable section
open scoped Classical
open Boost.Offset

namespace Boost.Joint.Bidding
variable {C : Type} [Fintype C] [AddCommGroup C] {m s : ℕ}
    (R : Fin m → Fin m → Quote C s)

namespace Choose

def price (i j : Fin m) := if j < i then (R i j).work + (R j i).work else 0

def cost (i : Fin m) := ∑ j, (price R i j + 1)

def score (i : Fin m) (v : Fin m → Wrd C s) (z : Wrd C s) :=
  ∑ j, if j < i then (R i j).hist (z - v j) + (R j i).hist (v j - z) else 0

def update (i : Fin m) (v : Fin m → Wrd C s) :=
  Function.update v i (pick false (score R i v))

def run : ℕ → Fin m → Wrd C s
  | 0 => 0
  | k+1 => if h : k < m then update R ⟨k,h⟩ (run k) else run k

end Choose

def bidPick := Choose.run R m

end Boost.Joint.Bidding

namespace Boost.Joint.Bidding
variable {C : Type} [Fintype C] [AddCommGroup C] {m s : ℕ}
    (R : Fin m → Fin m → Quote C s)

namespace Choose

theorem triangular (f : Fin m → Fin m → ℕ) :
    offSum f = ∑ i, ∑ j, if j < i then f i j + f j i else 0 := by
  have split (i j : Fin m) : (if j < i then f i j + f j i else 0) =
      (if j < i then f i j else 0) + (if j < i then f j i else 0) := by
    split <;> simp
  simp_rw [split, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then f j i else 0)]
  unfold offSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h.ne, h, h.not_gt]
  · simp [h]
  · simp [h.ne', h, h.not_gt]

omit [Fintype C] [AddCommGroup C] in
theorem cost_sum : (∑ i, cost R i) = m ^ 2 + bidWork R := by
  rw [bidWork, triangular]
  simp [cost, price, Finset.sum_add_distrib, pow_two, add_comm]

theorem mass_score (i : Fin m) (v : Fin m → Wrd C s) (w : Wrd C s) (k : ℕ) :
    mass (score R i v) w k = ∑ j, if j < i then
      mass (R i j).hist (w - v j) k + mass (R j i).hist (v j - w) k else 0 := by
  unfold mass score
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j < i
  · simp only [if_pos h, ite_add_zero, Finset.sum_add_distrib]
    congr 1
    · refine Fintype.sum_equiv (Equiv.subRight (v j)) _ _ fun z => ?_
      simp only [Equiv.subRight_apply, Pi.sub_apply, sub_left_inj]
    · refine Fintype.sum_equiv (Equiv.subLeft (v j)) _ _ fun z => ?_
      simp only [Equiv.subLeft_apply, Pi.sub_apply, sub_right_inj]
  · simp [h]

theorem total (i : Fin m) (v : Fin m → Wrd C s) :
    (∑ z, score R i v z) = ∑ j, if j < i then
      (∑ z, (R i j).hist z) + (∑ z, (R j i).hist z) else 0 := by
  simpa only [mass_zero] using mass_score R i v 0 0

theorem run_succ (i : Fin m) : run R (i.val+1) = update R i (run R i.val) := by
  rw [run, dif_pos i.isLt]

theorem stable (i : Fin m) {k l : ℕ} (hi : i.val < k) (hl : k ≤ l) : run R l i = run R k i := by
  induction l, hl using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [run]
    split
    · rename_i h
      have ne : i ≠ (⟨t,h⟩ : Fin m) := fun he => by
        have : i.val = t := congrArg Fin.val he
        omega
      rw [update, Function.update_of_ne ne, ih]
    · exact ih

theorem chosen (i : Fin m) : bidPick R i = pick false (score R i (run R i.val)) := by
  rw [bidPick, stable R i (Nat.lt_succ_self _) i.isLt, run_succ, update,
    Function.update_self]

theorem row_bound (i : Fin m) : Fintype.card C ^ s *
    (∑ j, if j < i then (R i j).hist (bidPick R i - bidPick R j) +
      (R j i).hist (bidPick R j - bidPick R i) else 0) ≤
    ∑ j, if j < i then (∑ z, (R i j).hist z) + (∑ z, (R j i).hist z) else 0 := by
  rw [← total R i (run R i.val)]
  refine le_trans (le_of_eq ?_) (pick_min (score R i (run R i.val)))
  rw [← chosen]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j < i
  · have he : bidPick R j = run R i.val j := stable R j h i.isLt.le
    rw [he]
  · simp [h]

end Choose

theorem bidPick_spec : Fintype.card C ^ s * bidHits R (bidPick R) ≤ bidMass R := by
  rw [bidHits, bidMass, Choose.triangular, Choose.triangular, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Choose.row_bound R i

end Boost.Joint.Bidding

namespace Boost.Joint.Bidding.Choose
open Tensor

variable {C I : Type} [Fintype C] [AddCommGroup C] {n m s : I → ℕ} {e : I → Val}
    {R : ∀ i, Fin (m i) → Fin (m i) → Quote C (s i)}

omit [AddCommGroup C] in
theorem offers_pull (hR : OffersOK n e R) {J : Type} (p : J → I) {d : J → Val}
    (he : Fast (n ∘ p) d (e ∘ p)) : OffersOK (n ∘ p) d (fun z => R (p z)) := by
  intro K q f i j hd
  exact hR (p ∘ q) i j (pullFast q hd he)

private theorem poly_sum (pm : Poly n m) (f : ∀ i, Fin (m i) → ℕ)
    (hf : Poly (n ∘ Sigma.fst) (fun z : Idx m => f z.1 z.2)) : Poly n (fun i => ∑ j, f i j) := by
  obtain ⟨k,hk⟩ := hf
  apply (pm.mul (((Poly.self n).add (.const 2)).pow k)).mono
  intro i
  calc
    _ ≤ ∑ _ : Fin (m i), (n i + 2) ^ k := Finset.sum_le_sum fun j _ => hk ⟨i,j⟩
    _ = _ := by simp

theorem score_poly (hR : OffersOK n e R) (pm : Poly n m) {u : ∀ i, Fin (m i)}
    (fu : FastN n e (fun i => (u i).val)) (v : ∀ i, Fin (m i) → Wrd C (s i)) :
    Poly n (fun i => ∑ z, score (R i) (u i) (v i) z) := by
  have he : Fast (n ∘ Sigma.fst) (ext e m) (e ∘ Sigma.fst) := Can.fst _ _
  have h1 := QuoteOK.poly (hR Sigma.fst (fun z => u z.1) (fun z => z.2) he (Fast.extend fu m) FastN.idx)
  have h2 := QuoteOK.poly (hR Sigma.fst (fun z => z.2) (fun z => u z.1) he FastN.idx (Fast.extend fu m))
  simp_rw [total]
  apply poly_sum pm
  apply (h1.add h2).mono
  intro z
  split <;> simp

theorem sum_can (pm : Poly n m) (fm : FastN n e m) (f t : ∀ i, Fin (m i) → ℕ)
    (body : Can (n ∘ Sigma.fst) (ext e m) (fun z => t z.1 z.2) (fun z => .nat (f z.1 z.2))) :
    Can n e (fun i => ∑ j, (t i j + 1)) (fun i => .nat (∑ j, f i j)) := by
  let wt (i : I) (j : Fin (m i)) : ℤ := f i j
  have h := Can.hist (e := e) pm (fun _ _ => 0) wt (fun z => t z.1 z.2) (.const 0)
    ((Can.pair (Can.const 0) body).le (by simp))
  have r := Can.read (n := n) (fun i k => Val.num (∑ j, if (0 : ℕ) = k then wt i j else 0))
    (fun _ => 0) (.const 0)
  have hs := Can.comp (Can.pair (Can.comp (Fast.pair Can.id fm) h) (Can.const 0)) r
  simpa only [if_true, zero_add, add_zero, wt, Val.nat, Nat.cast_sum] using hs

private theorem pair_can (hs : Short n s) (fs : FastN n e s) (pm : Poly n m) (hR : OffersOK n e R)
    {u j : ∀ i, Fin (m i)} (fu : FastN n e (fun i => (u i).val)) (fj : FastN n e (fun i => (j i).val))
    {w v : ∀ i, Wrd C (s i)} (fw : FastV n e w) (fv : FastV n e v)
    {k : I → ℕ} (fk : FastN n e k) (hk : ∀ i, k i ≤ s i) :
    Can n e (fun i => price (R i) (u i) (j i)) (fun i => .nat (if j i < u i then
      mass (R i (u i) (j i)).hist (w i - v i) (k i) +
      mass (R i (j i) (u i)).hist (v i - w i) (k i) else 0)) := by
  have h1 := QuoteOK.cost (hR id u j Can.id fu fj) id (fun i => w i - v i) k Can.id
    (FastV.sub hs fs fw fv) fk hk
  have h2 := QuoteOK.cost (hR id j u Can.id fj fu) id (fun i => v i - w i) k Can.id
    (FastV.sub hs fs fv fw) fk hk
  have sum := Search.post (Can.pair h1 h2) (FastN.add (Can.fst _ _) (Can.snd _ _))
  have lt : FastP n e (fun i => j i < u i) :=
    fj.lt fu (pm.mono fun i => (j i).isLt.le) (pm.mono fun i => (u i).isLt.le)
  apply Can.cond lt
  · refine ((sum.weaken Subtype.val).le ?_).congr ?_
    · intro z
      simp [price, z.property]
    · intro z
      simp [z.property]
  · apply (Fast.any (FastN.const 0) _).congr
    intro z
    simp [z.property]

theorem score_ok (hs : Short n s) (fs : FastN n e s) (pm : Poly n m) (fm : FastN n e m)
    (hR : OffersOK n e R) {u : ∀ i, Fin (m i)} (fu : FastN n e (fun i => (u i).val))
    {v : ∀ i, Fin (m i) → Wrd C (s i)} (fv : Fast n e (fun i => .tab fun j => vec (v i j))) :
    MassOK n e (fun i => cost (R i) (u i)) (fun i => score (R i) (u i) (v i)) := by
  intro J p d w k he fw fk hk
  simp_rw [mass_score]
  apply sum_can (pm.comp p) (pullFast p he fm) _ (fun i => price (R (p i)) (u (p i)))
  let len := m ∘ p
  let q (z : Idx len) := p z.1
  have hx : Fast ((n ∘ p) ∘ Sigma.fst) (ext d len) (e ∘ q) := Fast.extend he len
  have hv : FastV ((n ∘ p) ∘ Sigma.fst) (ext d len) (fun z => v (q z) z.2) :=
    Fast.get (len := m ∘ q) (f := fun z j => vec (v (q z) j)) (pullFast q hx fv)
      (fun z => z.2) (FastN.idx (n := n ∘ p) (len := len) (e := d)) (pm.comp q)
  exact pair_can (u := fun z => u (q z)) (j := fun z => z.2) (w := fun z => w z.1)
    (k := k ∘ Sigma.fst) (hs.comp q) (pullFast q hx fs) (pm.comp q) (offers_pull hR q hx)
    (pullFast q hx fu) (FastN.idx (n := n ∘ p) (len := len) (e := d))
    (Fast.extend fw len) hv (Fast.extend fk len) (fun z => hk z.1)

end Boost.Joint.Bidding.Choose

namespace Boost.Joint.Bidding
open Tensor

variable {C I : Type} [Fintype C] [AddCommGroup C] {n m s : I → ℕ} {e : I → Val}
    {R : ∀ i, Fin (m i) → Fin (m i) → Quote C (s i)}

namespace Choose

omit [AddCommGroup C] in
private theorem table_update (pm : Poly n m) (fm : FastN n e m)
    {v : ∀ i, Fin (m i) → Wrd C (s i)} (fv : Fast n e (fun i => .tab fun j => vec (v i j)))
    {u : ∀ i, Fin (m i)} (fu : FastN n e (fun i => (u i).val))
    {w : ∀ i, Wrd C (s i)} (fw : FastV n e w) :
    Can n e m (fun i => .tab fun j => vec (Function.update (v i) (u i) (w i) j)) := by
  have old := Fast.get (len := m ∘ Sigma.fst) (f := fun z j => vec (v z.1 j))
    (Fast.extend fv m) (fun z => z.2) FastN.idx (pm.comp Sigma.fst)
  have eq := FastN.eq FastN.idx (Fast.extend fu m) pm.index
    ((pm.mono fun i => (u i).isLt.le).comp Sigma.fst)
  refine (Can.tabBound (b := fun _ => 1) pm fm _ (fun _ => Nat.one_pos)
    (Fast.any ((eq.ite (Fast.extend fw m) old).congr ?_) _)).le (by simp)
  intro z
  by_cases h : z.2 = u z.1
  · simp [h]
  · simp [h, show z.2.val ≠ (u z.1).val from mt Fin.ext h]

private theorem update_ok (hs : Short n s) (fs : FastN n e s) (pm : Poly n m) (fm : FastN n e m)
    (hR : OffersOK n e R) {u : ∀ i, Fin (m i)} (fu : FastN n e (fun i => (u i).val))
    {v : ∀ i, Fin (m i) → Wrd C (s i)} (fv : Fast n e (fun i => .tab fun j => vec (v i j))) :
    Can n e (fun i => cost (R i) (u i)) (fun i => .tab fun j => vec (update (R i) (u i) (v i) j)) := by
  have picked := pick_ok false (fun i => score (R i) (u i) (v i)) hs fs
    (score_poly hR pm fu v) (score_ok hs fs pm fm hR fu fv)
  apply serial (keep picked)
  apply (table_update (u := u) (v := v) (w := fun i => pick false (score (R i) (u i) (v i)))
    pm (Fast.comp (Can.fst _ _) fm) (Fast.comp (Can.fst _ _) fv) (Fast.comp (Can.fst _ _) fu)
    (Can.snd _ _)).le
  intro i
  simp [cost, Finset.sum_add_distrib]

end Choose

open Choose in
theorem bidPick_ok (R : ∀ i, Fin (m i) → Fin (m i) → Quote C (s i))
    (hs : Short n s) (fs : FastN n e s) (pm : Poly n m) (fm : FastN n e m) (hR : OffersOK n e R) :
    Can n e (fun i => m i ^ 2 + bidWork (R i)) (fun i => Val.tab fun j => vec (bidPick (R i) j)) := by
  let state (i : I) (k : ℕ) := Val.tab fun j => vec (run (R i) k j)
  let env (z : Idx m) := Val.pair (ext e m z) (state z.1 z.2.val)
  let time (z : Idx m) := cost (R z.1) z.2
  let budget (i : I) := m i ^ 2 + bidWork (R i)
  have bound : ∀ i, m i ≤ budget i := fun i => (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (Nat.le_add_right _ _)
  have init : Can n e m (fun i => state i 0) := by
    exact (Can.tabBound (b := fun _ => 1) pm fm (fun i j => vec (run (R i) 0 j))
      (fun _ => Nat.one_pos) (Fast.any (FastV.const (hs.comp Sigma.fst)
        (Fast.extend fs m) (0 : C)) _)).le (by simp)
  have body : Can (n ∘ Sigma.fst) env time (fun z => state z.1 (z.2.val + 1)) := by
    have he : Fast (n ∘ Sigma.fst) env (e ∘ Sigma.fst) := Fast.fst (Can.fst _ _)
    have fu : FastN (n ∘ Sigma.fst) env (fun z => z.2.val) := Fast.snd (Can.fst _ _)
    apply (update_ok (u := fun z => z.2) (v := fun z => run (R z.1) z.2.val)
      (hs.comp Sigma.fst) (pullFast Sigma.fst he fs) (pm.comp Sigma.fst)
      (pullFast Sigma.fst he fm) (offers_pull hR Sigma.fst he) fu (Can.snd _ _)).congr
    intro z
    unfold state
    rw [run_succ]
    rfl
  have start := (Can.pair (Fast.pair Can.id fm) init).le (s := budget) (by simpa using bound)
  apply serial start
  have loop := Can.iter (e := e) pm state time body
  have htime : (fun i => ∑ j : Fin (m i), (time ⟨i,j⟩ + 1)) = budget + m := by
    funext i
    simp only [time, Finset.sum_add_distrib, cost_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, Pi.add_apply, budget]
  rw [htime] at loop
  exact loop.mono (.add (.of_le fun _ => le_rfl) (.of_le bound))

end Boost.Joint.Bidding

namespace Boost.Joint

theorem auction_goal : AuctionGoal := by
  intro C I instC instG n m s e R hs fs pm fm hR
  exact ⟨fun i => Bidding.bidPick (R i), Bidding.bidPick_ok R hs fs pm fm hR,
    fun i => Bidding.bidPick_spec (R i)⟩

end Boost.Joint
