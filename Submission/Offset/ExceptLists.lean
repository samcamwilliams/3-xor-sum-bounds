/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.ExceptSplit

noncomputable section
open scoped Classical
namespace Boost.Offset
open Finset

namespace Except

variable {A B C G K H E : Type} {L s m : ℕ}

def width (sets : Wrd (Finset A) s) (B : Type) [Fintype B] :=
  (∏ t, (sets t).card) * Fintype.card B ^ s

def tickets [Fintype A] (sets : Wrd (Finset A) s) (B : Type) [Fintype B] :
    Fin (width sets B) ≃ Part sets × Wrd B s :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Radix.enum sets) (Radix.all s))

def build [Fintype A] [Fintype B] [Fintype G] (sets : Wrd (Finset A) s)
    (header : Wrd A s → Wrd B s → Wrd G s)
    (color : Wrd A s → Wrd B s → Wrd C s) (wt : Wrd A s → Wrd B s → ℤ) : Side C A s where
  len := width sets B
  key k := Radix.code (header (tickets sets B k).1.val (tickets sets B k).2)
  color k := color (tickets sets B k).1.val (tickets sets B k).2
  data k := (tickets sets B k).1.val
  wt k := wt (tickets sets B k).1.val (tickets sets B k).2

variable [Fintype K] [Fintype H] [Fintype E] [AddCommGroup K] [AddCommGroup H]
  [AddCommGroup C] (cap : ℕ) (w : Fin L → K × H) (P : Plan (K × H) L m s)
  (D : Job (K × H) E C s) (a b : Wrd (K × H) s)

def header (v : Wrd (K × Cube L) s) (u : Wrd E s) := fun t => (chart w (v t),u t)

def xArg (q : Wrd (Cube L) s) (h : Wrd ((K × H) × E) s) :=
  a - Prod.fst ∘ h - bits w ∘ q

def lSide : Sides C (Cube L) m s := fun i j =>
  build (qSets (sectionMask cap P i j)) (fun _ h => h)
    (fun q h => D.f (xArg w a q h) (Prod.snd ∘ h))
    (fun q h => D.wf (xArg w a q h) (Prod.snd ∘ h))

def rColor (i j : Fin m) (v : Wrd (K × Cube L) s) (u : Wrd E s) :=
  D.tag (leftAt w a v + rightAt w P b i v) - D.g (rightAt w P b j v) u

def rSide : Sides C (K × Cube L) m s := fun i j =>
  build (vSets K (sectionMask cap P i j)) (header w)
    (rColor w P D a b i j) (fun v u => D.wg (rightAt w P b j v) u)

end Except

open Boost.Offset.Except

variable {K H E C : Type} {L s m : ℕ} [Fintype K] [Fintype H] [Fintype E]
  [AddCommGroup K] [AddCommGroup H] [AddCommGroup C]
  (cap : ℕ) (w : Fin L → K × H) (P : Plan (K × H) L m s)
  (D : Job (K × H) E C s) (a b : Wrd (K × H) s)

def planDuels : Fin m → Fin m → Duel C s :=
  duels (lSide cap w P D a) (rSide cap w P D a b)

namespace Except

omit [AddCommGroup C] in
theorem sync_sum {M : Type} [AddCommMonoid M] (U : Wrd (Mask L) s)
    (f : Wrd (Cube L) s → Wrd ((K × H) × E) s → Wrd (K × Cube L) s → Wrd E s → M) :
    (∑ x : Fin (width (qSets U) ((K × H) × E)), ∑ y : Fin (width (vSets K U) E),
      let p := tickets (qSets U) ((K × H) × E) x
      let r := tickets (vSets K U) E y
      if Radix.code p.2 = Radix.code (header w r.1.val r.2) then f p.1.val p.2 r.1.val r.2 else 0) =
    ∑ z : Wrd (K × Cube L) s, ∑ u : Wrd E s,
      f (low U z).val (header w (high U z).val u) (high U z).val u := by
  let g (p : Part (qSets U) × Wrd ((K × H) × E) s) (r : Part (vSets K U) × Wrd E s) :=
    if Radix.code p.2 = Radix.code (header w r.1.val r.2) then f p.1.val p.2 r.1.val r.2 else 0
  let h (r : Part (qSets U) × Part (vSets K U)) :=
    ∑ u : Wrd E s, f r.1.val (header w r.2.val u) r.2.val u
  refine Eq.trans ?_ (Equiv.sum_comp (splitEquiv (K := K) U) h).symm
  refine Eq.trans (Equiv.sum_comp (tickets (qSets U) ((K × H) × E))
    (fun p => ∑ y, g p (tickets (vSets K U) E y))) ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type h]
  apply sum_congr rfl; intro q _
  rw [sum_comm]
  refine Eq.trans (Equiv.sum_comp (tickets (vSets K U) E) (fun r => ∑ k, g (q,k) r)) ?_
  rw [Fintype.sum_prod_type]
  simp only [g,h,Radix.code_injective.eq_iff,Fintype.sum_ite_eq']

omit [Fintype K] [Fintype H] [Fintype E] in
theorem color_eq (δ : Fin m → Wrd C s) (i j : Fin m) (z : Wrd (K × Cube L) s) (u : Wrd E s) :
    (D.f (leftAt w a z) u - (D.tag (leftAt w a z + rightAt w P b i z) - D.g (rightAt w P b j z) u)
      = δ i - δ j) ↔ hit w P D a b δ i j z u := by
  unfold hit
  rw [sub_sub_eq_add_sub, sub_eq_sub_iff_add_eq_add, add_comm (δ i)]

private theorem ite3 {P Q R : Prop} (d : Decidable (P ∧ Q ∧ R)) [Decidable P] [Decidable Q]
    [Decidable R] (v : ℤ) : @ite ℤ (P ∧ Q ∧ R) d v 0 =
    if P then (if Q then (if R then v else 0) else 0) else 0 := by
  split_ifs <;> tauto

set_option maxHeartbeats 350000 in
theorem side_answer (δ : Fin m → Wrd C s) (i j : Fin m) (z : Wrd (K × Cube L) s) :
    (lSide cap w P D a i j).answer merge (rSide cap w P D a b i j) (δ i - δ j) z =
      ∑ u, entry w P D a b δ i j z u := by
  let U := sectionMask cap P i j
  let f (q : Wrd (Cube L) s) (h : Wrd ((K × H) × E) s) (v : Wrd (K × Cube L) s) (u : Wrd E s) :=
    if D.f (xArg w a q h) (Prod.snd ∘ h) - rColor w P D a b i j v u = δ i - δ j ∧
      mixed merge q v = z then D.wf (xArg w a q h) (Prod.snd ∘ h) * D.wg (rightAt w P b j v) u else 0
  have aux := sync_sum w U f
  simp only [Side.answer,lSide,rSide,build]
  simp only [f,ite_and] at aux
  refine Eq.trans ?_ (aux.trans ?_)
  · apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y _
    exact @ite3 _ _ _ _ _ _ _ _
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · apply sum_congr rfl; intro u _
    have hx : xArg w a (low U z).val (header w (high U z).val u) = leftAt w a z :=
      (left_eq w a z U).symm
    have hu : Prod.snd ∘ header w (high U z).val u = u := rfl
    have hr : rightAt w P b j (high U z).val = rightAt w P b j z :=
      (right_eq cap w P b i j z).symm
    have ht : leftAt w a (high U z).val + rightAt w P b i (high U z).val =
        leftAt w a z + rightAt w P b i z := (sum_eq cap w P a b i j z).symm
    simp only [hx,hu,rColor,ht,hr,halves,if_true,entry,color_eq]
  · intro z' _ hne; simp [halves,hne]

theorem correction_eq (δ : Fin m → Wrd C s) :
    sideAnswers merge (lSide cap w P D a) (rSide cap w P D a b) δ = correction w P D a b δ := by
  funext i z
  simp only [sideAnswers,correction,side_answer]

end Except
end Boost.Offset
