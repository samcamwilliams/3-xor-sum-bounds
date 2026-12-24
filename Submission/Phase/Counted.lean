/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Phase.Budget

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Phase
open Mid (Bits)

variable {m n L R U : ℕ}

private lemma countBound (X : Fin m → Fin n) (x : Bits m) (i : Fin n) :
    counts X x i ≤ size X i := by
  unfold counts size
  have dec : (fun j => Classical.propDecidable (X j = i)) =
      (inferInstance : DecidablePred (fun j => X j = i)) := Subsingleton.elim _ _
  rw [dec]
  exact Lock.weight_le _

private lemma productUpper (p : Fin n → ℚ) (b : Fin n → ℕ) (hL : 0 < L)
    (hn : ∀ i, 0 ≤ p i) (hi : ∀ i, p i ^ L * 2 ^ b i ≤ 2)
    (hb : U * L + n ≤ ∑ i, b i) : (∏ i, p i) * 2 ^ U ≤ 1 := by
  have bound := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => mul_nonneg (pow_nonneg (hn i) L) (by positivity : 0 ≤ (2 : ℚ) ^ b i))
    (fun i _ => hi i)
  rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow_eq_pow_sum,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at bound
  apply le_of_pow_le_pow_left₀ hL.ne' (by norm_num)
  rw [one_pow, mul_pow, ← pow_mul]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2 : ℚ) ^ n)
  rw [one_mul, mul_assoc, ← pow_add]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hb)
    (pow_nonneg (Finset.prod_nonneg fun i _ => hn i) L)).trans bound

private lemma productLower (p : Fin n → ℚ) (b : Fin n → ℕ) (hL : 0 < L)
    (hn : 0 ≤ ∏ i, p i) (lo : ∀ i, 1 ≤ p i ^ L * 2 ^ b i)
    (hb : (∑ i, b i) ≤ U * L) : 1 ≤ (∏ i, p i) * 2 ^ U := by
  have bound := Finset.one_le_prod (s := Finset.univ) (fun i _ => lo i)
  rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow_eq_pow_sum] at bound
  apply le_of_pow_le_pow_left₀ hL.ne' (mul_nonneg hn (by positivity))
  rw [one_pow, mul_pow, ← pow_mul]
  exact bound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hb)
    (pow_nonneg hn L))

theorem counted : Counted := by
  intro mass m n L R U V cap X u code hL
  obtain ⟨nn, total, fiber⟩ := mass X u.law (fun i => (code i).fair)
  have point (x : Bits m) (i : Fin n) := (code i).fair.nn _ (countBound X x i)
  constructor
  · constructor
    · intro x
      unfold retain
      split
      · exact nn x
      · exact le_rfl
    · intro x
      unfold retain
      split
      · rename_i hx
        exact productUpper (fun i => u.law (size X i) (counts X x i))
          (fun i => u.bits (size X i) (counts X x i)) hL (point x)
          (fun i => (code i).high _ (countBound X x i)) hx.1
      · simp
    · intro c
      have dec : (fun a b : Fin m => Classical.propDecidable (a = b)) =
          (inferInstance : DecidableEq (Fin m)) := Subsingleton.elim _ _
      rw [dec]
      by_cases hit : ∃ x, counts X x = c ∧ trim X u L U V cap x
      · obtain ⟨x, rfl, hx⟩ := hit
        have upper : (∑ z, @ite ℚ (counts X z = counts X x) (Classical.propDecidable _)
            (retain X u L U V cap z) 0) ≤
            ∑ z, if counts X z = counts X x then prob X u.law z else 0 := by
          apply Finset.sum_le_sum
          intro z _
          by_cases he : counts X z = counts X x
          · rw [if_pos he, if_pos he, retain]
            split
            · exact le_rfl
            · exact nn z
          · simp [he]
        rw [fiber x] at upper
        refine (mul_le_mul_of_nonneg_right upper (by positivity : 0 ≤ (2 : ℚ) ^ V)).trans ?_
        exact productUpper (fun i => units u.law (size X i) (counts X x i))
          (fun i => u.cnt (size X i) (counts X x i)) hL
          (fun i => mul_nonneg (Nat.cast_nonneg _) (point x i))
          (fun i => (code i).cnt _ (countBound X x i)) hx.2.1
      · rw [Finset.sum_eq_zero]
        · simp
        · intro x _
          split
          · rename_i he
            rw [retain, if_neg (fun hx => hit ⟨x, he, hx⟩)]
          · rfl
  · intro z
    let good := Finset.univ.filter fun x => toll X u.bits x ≤ z * L
    have lower : (∑ _x ∈ good, (1 : ℚ)) ≤ ∑ x ∈ good, prob X u.law x * 2 ^ z := by
      apply Finset.sum_le_sum
      intro x hx
      exact productLower (fun i => u.law (size X i) (counts X x i))
        (fun i => u.bits (size X i) (counts X x i)) hL (nn x)
        (fun i => (code i).low _ (countBound X x i)) (Finset.mem_filter.mp hx).2
    rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at lower
    have bound := lower.trans (mul_le_mul_of_nonneg_right
      (Finset.sum_le_univ_sum_of_nonneg nn) (by positivity))
    rw [total, one_mul] at bound
    rw [Fintype.card_subtype]
    change good.card ≤ 2 ^ z
    exact_mod_cast bound

private def changed (X : Fin m → Fin n) (x x' : Bits m) :=
  (Finset.univ.filter fun j => x j ≠ x' j).image X

private lemma sameCount (X : Fin m → Fin n) (x x' : Bits m) (i : Fin n)
    (hi : i ∉ changed X x x') : counts X x' i = counts X x i := by
  unfold counts
  have he : (fun j : {j // X j = i} => x' j.val) = (fun j => x j.val) := by
    funext j
    symm
    by_contra h
    exact hi (Finset.mem_image.mpr ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
      j.property⟩)
  rw [he]

private lemma changeSum (s : Finset (Fin n)) (g g' : Fin n → ℕ) (hs : s.card ≤ U)
    (bound : ∀ i, g' i ≤ R) (same : ∀ i, i ∉ s → g' i = g i) :
    (∑ i, g' i) ≤ (∑ i, g i) + U * R := by
  calc
    _ ≤ ∑ i, (g i + if i ∈ s then R else 0) := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact (bound i).trans (Nat.le_add_left _ _)
      · rename_i hi
        simp [same i hi]
    _ = (∑ i, g i) + s.card * R := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right R hs) _

theorem close : Close := by
  intro m f n R r X Y a b x x' y y' ha hb hx hy
  have sx : (changed X x x').card ≤ 6 * r := Finset.card_image_le.trans hx
  have sy : (changed Y y y').card ≤ 6 * r := Finset.card_image_le.trans hy
  constructor
  · unfold toll
    apply changeSum _ _ _ sx (fun i => ha i _ (countBound X x' i))
    intro i hi
    rw [sameCount X x x' i hi]
  · have both : (changed X x x' ∪ changed Y y y').card ≤ 12 * r :=
      (Finset.card_union_le _ _).trans (by omega)
    unfold sumCost
    apply changeSum _ _ _ both (fun i => hb i _ _ (countBound X x' i) (countBound Y y' i))
    intro i hi
    rw [sameCount X x x' i (fun h => hi (Finset.mem_union_left _ h)),
      sameCount Y y y' i (fun h => hi (Finset.mem_union_right _ h))]

end Boost.Phase
