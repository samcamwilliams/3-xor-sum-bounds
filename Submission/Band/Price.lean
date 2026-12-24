/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Band.Star
import Submission.OAI.LinearAlgebra.SpectralBooks.SiteRankFunctional
import Submission.OAI.LinearAlgebra.SpectralBooks.PlacementDiagonal
import Submission.OAI.LinearAlgebra.SpectralBooks.MaskDiagonalPrice
import Submission.OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.ShortenPrice

noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open Fintype (card)

namespace Boost.Curve
namespace RibbonPrice

variable {Z : Type} [MetricSpace Z] (P : SpectralPlacementPrices ℚ Z)
variable {I : Type} [Fintype I] [Nonempty I] (s : I → Z)
variable {A : Type} [Fintype A] [Nonempty A]

private theorem maskCost [DecidableEq I] (S : Finset I) (hs : S.Nonempty) :
    P.price (Raw.maskDiagonal ℚ S A) s = Real.logb 2 (card A) * P.diagonal (S.image s) := by
  let σ : S ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have hm (i : I) : i ∈ S ↔ ∃ j, σ j = i :=
    ⟨fun hi => ⟨⟨i,hi⟩, rfl⟩, by rintro ⟨j,rfl⟩; exact j.property⟩
  let : Nonempty S := hs.to_subtype
  have him : Finset.univ.image (s ∘ σ) = S.image s := by
    ext z
    simp [σ, Function.comp_def]
  rw [← him, ← P.price_binaryDiagonal_eq, P.group]
  rcases P.all_zero_or_normalized_at s with hz | ⟨φ, c, _, hp⟩
  · simp [hz]
  rw [hp, hp, rawLogPrice, rawLogPrice, Raw.ofRaw_group_diagonal_eq_mask σ S hm,
    ofRaw_maskDiagonal_equiv S hs (Fintype.equivFin A), maskDiagonal_log_price φ S hs
      Fintype.card_pos]
  ac_rfl

variable {L : I → Type} [∀ i, Fintype (L i)]

private def cost (f : (∀ i, L i) → ℚ) := P.price ⟨L, inferInstance, f⟩ s

private theorem combine {f g : (∀ i, L i) → ℚ} {r t : ℝ}
    (hf : cost P s f ≤ r) (hg : cost P s g ≤ t) :
    cost P s (fun x => f x * g x) ≤ r + t := by
  let U : Raw I ℚ := ⟨L, inferInstance, f⟩
  let V : Raw I ℚ := ⟨L, inferInstance, g⟩
  refine le_trans (P.placed_mono s (Y := U.mul V)
    (Raw.restrict_by_read (fun _ a => (a, a)) (fun _ => rfl))) ?_
  refine le_trans ?_ (add_le_add hf hg)
  change P.price (U.mul V) s ≤ P.price U s + P.price V s
  rcases P.all_zero_or_normalized_at s with hz | ⟨φ, c, hc, hp⟩
  · simp [hz]
  rw [hp, hp, hp]
  by_cases h : U.coeff = 0 ∨ V.coeff = 0
  · have hz : (U.mul V).coeff = 0 := by
      rcases h with h | h <;> funext x <;> simp [Raw.mul, h]
    rw [rawLogPrice_zero φ c _ hz]
    exact add_nonneg (rawLogPrice_nonneg φ hc.le U) (rawLogPrice_nonneg φ hc.le V)
  · exact (rawLogPrice_mul φ c U V (not_or.mp h).1 (not_or.mp h).2).le

private theorem pair [DecidableEq I] (i j : I) (hne : i ≠ j)
    (u : L i → A) (v : L j → A) :
    cost P s (fun x => if u (x i) = v (x j) then 1 else 0) ≤
      Real.logb 2 (card A) * dist (s i) (s j) := by
  have hp := maskCost (A := A) P s {i,j} (by simp)
  rw [Finset.image_insert, Finset.image_singleton, P.diagonal_pair] at hp
  refine le_trans (P.placed_mono s ?_) hp.le
  let g (k : I) (x : L k) : A := if h : k = i then u (h ▸ x) else
    if h : k = j then v (h ▸ x) else Classical.arbitrary A
  apply Raw.restrict_by_read (fun k x _ => g k x)
  intro x
  rw [Raw.maskDiagonal_coeff_at {i,j} (Finset.mem_insert_self _ _)]
  change (if u (x i) = v (x j) then (1 : ℚ) else 0) =
    if ∀ k, k ∈ ({i,j} : Finset I) → g k (x k) = g i (x i) then 1 else 0
  simp only [Finset.forall_mem_insert]
  simp [g, hne, eq_comm]

private theorem triple [DecidableEq I] (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (u : L i → A) (v : L j → A) (w : L k → A) :
    cost P s (fun x => if u (x i) = v (x j) ∧ u (x i) = w (x k) then 1 else 0) ≤
      Real.logb 2 (card A) * P.diagonal {s i,s j,s k} := by
  have hp := maskCost (A := A) P s {i,j,k} (by simp)
  rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton] at hp
  refine le_trans (P.placed_mono s ?_) hp.le
  let g (l : I) (x : L l) : A := if h : l = i then u (h ▸ x) else
    if h : l = j then v (h ▸ x) else if h : l = k then w (h ▸ x) else Classical.arbitrary A
  apply Raw.restrict_by_read (fun l x _ => g l x)
  intro x
  rw [Raw.maskDiagonal_coeff_at {i,j,k} (Finset.mem_insert_self _ _)]
  change (if u (x i) = v (x j) ∧ u (x i) = w (x k) then (1 : ℚ) else 0) =
    if ∀ l, l ∈ ({i,j,k} : Finset I) → g l (x l) = g i (x i) then 1 else 0
  simp only [Finset.forall_mem_insert]
  simp [g, hij, hik, hjk, eq_comm]

private def extra (T : Raw.{0} I ℚ) (Q : Type) : Option I → Type
  | none => Q
  | some i => T.Leg i

private instance extraFinite (T : Raw.{0} I ℚ) (Q : Type) [Fintype Q] :
    ∀ j, Fintype (extra T Q j)
  | none => inferInstanceAs (Fintype Q)
  | some i => T.finiteLeg i

private theorem contract (p : Z) (T : Raw.{0} I ℚ) {Q : Type} [Fintype Q]
    (f : (∀ i, extra T Q i) → ℚ) (d : Q → ℚ)
    (h : ∀ x : ∀ i, T.Leg i, T.coeff x = ∑ q : Q,
      f ((Equiv.piOptionEquivProd (β := extra T Q)).symm (q,x)) * d q) :
    P.price T s ≤ cost P (Option.rec p s) f := by
  let : DecidableEq (Option I) := fun _ _ => Classical.propDecidable _
  let U : Raw (Option I) ℚ := ⟨extra T Q, inferInstance, f⟩
  let M : ∀ i, (T.group some).Leg i → U.Leg i → ℚ := fun i =>
    match i with
    | none => fun _ q => d q
    | some j => fun x y => if y = x ⟨j,rfl⟩ then 1 else 0
  refine le_trans (P.group T some (Option.rec p s)).le (P.placed_mono _ (Y := U) ?_)
  refine ⟨M, fun x => ?_⟩
  let z : ∀ i, T.Leg i := fun i => x (some i) ⟨i,rfl⟩
  change T.coeff z = _
  rw [h]
  let e := Equiv.piOptionEquivProd (β := extra T Q)
  calc
    _ = ∑ q : Q, ∑ y : ∀ i, T.Leg i, f (e.symm (q,y)) *
        (d q * ∏ i, (if y i = z i then (1 : ℚ) else 0)) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      simp_rw [Fintype.prod_boole]
      have he (y : ∀ i, T.Leg i) : (∀ i, y i = z i) ↔ y = z := funext_iff.symm
      simp [he, mul_ite, e]
    _ = _ := by
      rw [← Fintype.sum_prod_type']
      symm
      apply Fintype.sum_equiv e
      intro y
      rw [Equiv.symm_apply_apply, Fintype.prod_option]
      rfl

variable {X Y O E W V : Type}
  [Fintype X] [Fintype Y] [Fintype O] [Fintype E] [Fintype W]

omit [Nonempty I] in
private theorem ribbon_sum (D : X → Y → O → E → W → I → ℤ)
    (u : (I × X) × E) (v : (I × O) × W × V) (w : Y × E × W × V) :
    (ribbon D u v w : ℚ) = ∑ q : X × O × Y × E × W × I,
      (if u.1.2 = q.1 then (1 : ℚ) else 0) *
      (if v.1.2 = q.2.1 then 1 else 0) *
      (if w.1 = q.2.2.1 then 1 else 0) *
      (if u.2 = w.2.1 ∧ u.2 = q.2.2.2.1 then 1 else 0) *
      (if v.2.1 = w.2.2.1 ∧ v.2.1 = q.2.2.2.2.1 then 1 else 0) *
      (if v.2.2 = w.2.2.2 then 1 else 0) *
      (if u.1.1 = v.1.1 ∧ u.1.1 = q.2.2.2.2.2 then 1 else 0) *
      D q.1 q.2.2.1 q.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
  rw [Finset.sum_eq_single (u.1.2, v.1.2, w.1, u.2, v.2.1, u.1.1)]
  · simp [ribbon, Prod.ext_iff, ite_mul, ← ite_and, and_comm, and_assoc]
  · intro q _ hq
    simp only [ite_mul, zero_mul, one_mul, ← ite_and]
    apply if_neg
    rintro ⟨⟨⟨⟨⟨⟨hx, ho⟩, hy⟩, _, he⟩, _, hw⟩, _⟩, _, hi⟩
    exact hq (Prod.ext hx.symm (Prod.ext ho.symm (Prod.ext hy.symm
      (Prod.ext he.symm (Prod.ext hw.symm hi.symm)))))
  · simp

end RibbonPrice

open RibbonPrice

theorem ribbon_price {X Y O E W V I Z : Type}
    [Fintype X] [Fintype Y] [Fintype O] [Fintype E] [Fintype W] [Fintype V]
    [Nonempty X] [Nonempty Y] [Nonempty O] [Nonempty E] [Nonempty W] [Nonempty V]
    [Fintype I] [Nonempty I]
    [MetricSpace Z] (D : X → Y → O → E → W → I → ℤ) (P : SpectralPlacementPrices ℚ Z)
    (a b c p : Z) :
    P.price (ofThree (fun u v w => (ribbon (V := V) D u v w : ℚ))) ![a,b,c] ≤
      Real.logb 2 (card X) * dist a p + Real.logb 2 (card O) * dist b p +
      Real.logb 2 (card Y) * dist c p + Real.logb 2 (card E) * P.diagonal {a,c,p} +
      Real.logb 2 (card W) * P.diagonal {b,c,p} + Real.logb 2 (card V) * dist b c +
      Real.logb 2 (card I) * P.diagonal {a,b,p} := by
  let T := ofThree (fun u v w => (ribbon (V := V) D u v w : ℚ))
  let Q := X × O × Y × E × W × I
  let L := extra T Q
  let s : Option (Fin 3) → Z := Option.rec p ![a,b,c]
  let d (q : Q) : ℚ := D q.1 q.2.2.1 q.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2
  have hx := pair (L := L) (A := X) P s (some 0) none (by decide)
    (fun u => u.1.2) (fun q => q.1)
  have ho := pair (L := L) (A := O) P s (some 1) none (by decide)
    (fun v => v.1.2) (fun q => q.2.1)
  have hy := pair (L := L) (A := Y) P s (some 2) none (by decide)
    (fun w => w.1) (fun q => q.2.2.1)
  have he := triple (L := L) (A := E) P s (some 0) (some 2) none
    (by decide) (by decide) (by decide) (fun u => u.2) (fun w => w.2.1) (fun q => q.2.2.2.1)
  have hw := triple (L := L) (A := W) P s (some 1) (some 2) none
    (by decide) (by decide) (by decide) (fun v => v.2.1) (fun w => w.2.2.1) (fun q => q.2.2.2.2.1)
  have hv := pair (L := L) (A := V) P s (some 1) (some 2) (by decide)
    (fun v => v.2.2) (fun w => w.2.2.2)
  have hi := triple (L := L) (A := I) P s (some 0) (some 1) none
    (by decide) (by decide) (by decide) (fun u => u.1.1) (fun v => v.1.1) (fun q => q.2.2.2.2.2)
  have bound := combine P s (combine P s (combine P s (combine P s (combine P s
    (combine P s hx ho) hy) he) hw) hv) hi
  refine le_trans (contract P ![a,b,c] p T _ d ?_) bound
  intro x
  exact ribbon_sum (V := V) D (x 0) (x 1) (x 2)

end Boost.Curve
