/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Phase.Trial

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Phase
open Mid (Bits)
open Lock (weight weight_le)

variable {m f n : ℕ}

private theorem weight_count {T : Type} [Fintype T] [DecidableEq T] (j : ℕ) :
    card {x : T → ZMod 2 // weight x = j} = (card T).choose j := by
  refine le_antisymm (Lock.weight_card j) ?_
  rw [← Fintype.card_finset_len]
  let ind (s : Finset T) := fun i => if i ∈ s then (1 : ZMod 2) else 0
  have supp (s : Finset T) : (Finset.univ.filter fun i => ind s i ≠ 0) = s := by
    ext i
    by_cases hi : i ∈ s <;> simp [ind, hi]
  refine Fintype.card_le_of_injective (fun s => ⟨ind s.val, by
    rw [weight, supp, s.property]⟩) ?_
  intro s t he
  have hi : ind s.val = ind t.val := congrArg Subtype.val he
  apply Subtype.ext
  exact (supp s.val).symm.trans (by rw [hi, supp])

private theorem weight_sum {T : Type} [Fintype T] [DecidableEq T] (g : ℕ → ℚ) :
    (∑ x : T → ZMod 2, g (weight x)) =
      ∑ j ∈ Finset.range (card T+1), (card T).choose j * g j := by
  have hw (x : T → ZMod 2) (_ : x ∈ Finset.univ) : weight x ∈ Finset.range (card T+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le x))
  rw [← Finset.sum_fiberwise_of_maps_to' hw g]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, weight_count]

private def localAvg (u : Law) (k : ℕ) (g : ℕ → ℚ) :=
  ∑ j ∈ Finset.range (k+1), units u k j * g j

private theorem counts_eq (X : Fin m → Fin n) (x : Bits m) (i : Fin n) :
    counts X x i = weight (T := {j // X j = i}) (fun j => x j.val) := by
  unfold counts
  congr 1
  exact Subsingleton.elim _ _

private theorem counts_bound (X : Fin m → Fin n) (x : Bits m) (i : Fin n) :
    counts X x i ≤ size X i := by
  rw [counts_eq]
  exact weight_le _

private theorem factor (X : Fin m → Fin n) (u : Law) (g : Fin n → ℕ → ℚ) :
    (∑ x, prob X u x * ∏ i, g i (counts X x i)) =
      ∏ i, localAvg u (size X i) (g i) := by
  let T (i : Fin n) := {j // X j = i}
  let e : Bits m ≃ (∀ i, T i → ZMod 2) :=
    ((Equiv.sigmaFiberEquiv X).symm.arrowCongr (Equiv.refl (ZMod 2))).trans
      (Equiv.piCurry (β := T) (fun _ _ => ZMod 2))
  let h (i : Fin n) (y : T i → ZMod 2) := u (size X i) (weight y) * g i (weight y)
  calc
    _ = ∑ y : ∀ i, T i → ZMod 2, ∏ i, h i (y i) := by
      refine Fintype.sum_equiv e _ _ fun x => ?_
      rw [prob, ← Finset.prod_mul_distrib]
      simp only [counts_eq]
      rfl
    _ = ∏ i, ∑ y, h i y := (Fintype.prod_sum h).symm
    _ = _ := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [show (∑ y, h i y) = _ from weight_sum (T := T i) (fun j => u (size X i) j * g i j)]
      simp only [localAvg, units, mul_assoc, size, T]

theorem product_mass : ProductMass := by
  intro m n X u hu
  refine ⟨fun x => Finset.prod_nonneg fun i _ => (hu i).nn _ (counts_bound X x i), ?_, ?_⟩
  · have hone (i : Fin n) : localAvg u (size X i) (fun _ => 1) = 1 := by
      simpa [localAvg] using (hu i).sum
    simpa [hone] using factor X u (fun _ _ => 1)
  intro x
  let g (i : Fin n) (j : ℕ) : ℚ := if j = counts X x i then 1 else 0
  calc
    _ = ∑ z, prob X u z * ∏ i, g i (counts X z i) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases he : counts X z = counts X x
      · simp [he, g]
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp he
        rw [if_neg he, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hi]), mul_zero]
    _ = _ := by
      rw [factor]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [localAvg, g, Finset.mem_range, Nat.lt_succ_of_le (counts_bound X x i)]

private theorem variance {Ω A : Type} [Fintype Ω] (p : Ω → ℚ) (c : Ω → Fin n → A)
    (L : Fin n → (A → ℚ) → ℚ) (b : Fin n → A → ℚ) (μ : Fin n → ℚ) (R : ℕ)
    (hn : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1)
    (hf : ∀ g : Fin n → A → ℚ, (∑ x, p x * ∏ i, g i (c x i)) = ∏ i, L i (g i))
    (hc : ∀ i, L i (fun a => b i a - μ i) = 0)
    (hb : ∀ i x, 0 ≤ b i (c x i) ∧ b i (c x i) ≤ R) :
    (∑ x, p x * ((∑ i, b i (c x i)) - ∑ i, μ i)^2) ≤ (n:ℚ)*R^2 := by
  let z (i : Fin n) (a : A) := b i a - μ i
  let d (i : Fin n) (x : Ω) := z i (c x i)
  have hz (i : Fin n) : (∑ x, p x * d i x) = 0 := by
    let g (k : Fin n) (a : A) := if i = k then z k a else 1
    have hh : (∏ k, L k (g k)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simpa [g, z] using hc i
    simpa [g, d, Finset.prod_ite_eq] using (hf g).trans hh
  have cross (i j : Fin n) (hij : i ≠ j) : (∑ x, p x * (d i x * d j x)) = 0 := by
    let g (k : Fin n) (a : A) := (if i = k then z k a else 1) * (if j = k then z k a else 1)
    have hh : (∏ k, L k (g k)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simpa [g, z, Ne.symm hij] using hc i
    simpa only [g, d, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ,
      if_true] using (hf g).trans hh
  have diag (i : Fin n) : (∑ x, p x * (d i x * d i x)) ≤ (R:ℚ)^2 := by
    calc
      _ ≤ ∑ x, (p x * (R:ℚ)^2 - 2 * μ i * (p x * d i x)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hs := pow_le_pow_left₀ (hb i x).1 (hb i x).2 2
        have hl := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg (μ i)) |>.trans hs) (hn x)
        unfold d z
        linarith only [hl]
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hz, hp]; ring
  calc
    _ = ∑ i, ∑ j, ∑ x, p x * (d i x * d j x) := by
      simp only [← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    _ ≤ ∑ _ : Fin n, (R:ℚ)^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_eq_single i (fun j _ h => cross i j (Ne.symm h)) (by simp)]
      exact diag i
    _ = _ := by simp

theorem tight : Tight := by
  intro m n X u b R hu hb
  obtain ⟨hn, hp, _⟩ := product_mass X u hu
  simp only [toll, Nat.cast_sum]
  refine variance (prob X u) (counts X) (fun i => localAvg u (size X i))
    (fun i j => b (size X i) j) (fun i => mean u b (size X i)) R hn hp (factor X u) ?_ ?_
  · intro i
    rw [localAvg]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hu i).sum, one_mul]
    exact sub_self _
  · intro i x
    exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hb i _ (counts_bound X x i))⟩

private def pairAvg (u v : Law) (k l : ℕ) (g : ℕ × ℕ → ℚ) :=
  localAvg u k (fun a => localAvg v l (fun b => g (a,b)))

private theorem pair_factor (X : Fin m → Fin n) (Y : Fin f → Fin n) (u v : Law)
    (g : Fin n → ℕ × ℕ → ℚ) :
    (∑ xy : Bits m × Bits f, prob X u xy.1 * prob Y v xy.2 *
      ∏ i, g i (counts X xy.1 i, counts Y xy.2 i)) =
      ∏ i, pairAvg u v (size X i) (size Y i) (g i) := by
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc, ← Finset.mul_sum]
  refine Eq.trans ?_ (factor X u (fun i a => localAvg v (size Y i) (fun b => g i (a,b))))
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [factor Y v (fun i b => g i (counts X x i,b))]

private theorem pair_center (u v : Law) (b : PairCost) (k l : ℕ) (hu : Fair u k) (hv : Fair v l) :
    pairAvg u v k l (fun a => b k l a.1 a.2 - joint u v b k l) = 0 := by
  simp only [pairAvg, localAvg, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hu.sum, hv.sum, one_mul]
  simp only [joint, Finset.mul_sum, mul_assoc, sub_self]

theorem tightPair : TightPair := by
  intro m f n X Y u v b R hu hv hb
  obtain ⟨hnu, hpu, _⟩ := product_mass X u hu
  obtain ⟨hnv, hpv, _⟩ := product_mass Y v hv
  have hp : (∑ xy : Bits m × Bits f, prob X u xy.1 * prob Y v xy.2) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hpv, mul_one, hpu]
  have h := variance (fun xy : Bits m × Bits f => prob X u xy.1 * prob Y v xy.2)
    (fun xy i => (counts X xy.1 i, counts Y xy.2 i))
    (fun i => pairAvg u v (size X i) (size Y i))
    (fun i a => b (size X i) (size Y i) a.1 a.2)
    (fun i => joint u v b (size X i) (size Y i)) R
    (fun xy => mul_nonneg (hnu xy.1) (hnv xy.2)) hp (pair_factor X Y u v)
    (fun i => pair_center u v b _ _ (hu i) (hv i))
    (fun i xy => ⟨Nat.cast_nonneg _, Nat.cast_le.mpr
      (hb i _ _ (counts_bound X xy.1 i) (counts_bound Y xy.2 i))⟩)
  simpa only [Fintype.sum_prod_type, sumCost, Nat.cast_sum] using h

end Boost.Phase
