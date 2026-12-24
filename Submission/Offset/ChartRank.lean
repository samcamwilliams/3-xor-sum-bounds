/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.MMBilinear
import Submission.Offset.Rank
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Boost.Offset

open Fintype

private theorem chartBlocks {V H : Type} [Fintype V] [Fintype H] [DecidableEq H]
    (f : V → H) {q : ℕ} (hq : 0 < q) (hv : card V ≤ card H * q) :
    ∃ (I : Type) (_ : Fintype I) (level : I → H) (code : V ↪ I × Fin q),
      card I ≤ 2 * card H ∧ ∀ v, level (code v).1 = f v := by
  let fiber := fun t => {v // f v = t}
  let width := fun t => card (fiber t) / q + 1
  let blocks := fun t => Fin (width t)
  have hsum : ∑ t, card (fiber t) = card V := by
    rw [← card_sigma]
    exact card_congr (Equiv.sigmaFiberEquiv f)
  have hdiv : (∑ t, card (fiber t) / q) ≤ card H := by
    apply Nat.le_of_mul_le_mul_right _ hq
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum (fun t _ => Nat.div_mul_le_self (card (fiber t)) q)).trans
      (hsum.le.trans hv)
  have hwidth (t : H) : Nonempty (fiber t ↪ blocks t × Fin q) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [card_prod, card_fin, card_fin, mul_comm]
    exact (Nat.lt_mul_div_succ _ hq).le
  let embed := Function.Embedding.sigmaMap (β := fiber) (β' := fun t => blocks t × Fin q)
    (Function.Embedding.refl H) (fun t => Classical.choice (hwidth t))
  let code := (Equiv.sigmaFiberEquiv f).symm.toEmbedding.trans
    (embed.trans (Equiv.sigmaProdDistrib blocks (Fin q)).symm.toEmbedding)
  refine ⟨Sigma blocks, inferInstance, Sigma.fst, code, ?_, fun _ => rfl⟩
  simp only [card_sigma, blocks, width, card_fin, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.cast_id, mul_one, two_mul]
  exact Nat.add_le_add_right hdiv _

private theorem chartBound {X Y Z I : Type} [Fintype I] {T : X → Y → Z → ℤ} {r D : ℕ}
    (hr : card I ≤ r) (hD : 0 < D) (a : I → X → ℤ) (b : I → Y → ℤ) (c : Z → I → ℤ)
    (hc : ∀ x y z, (∑ i, c z i * (a i x * b i y)) = (D : ℤ) * T x y z) : Cheap T r := by
  obtain ⟨e⟩ : Nonempty (I ↪ Fin r) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hr)
  refine ⟨D, hD, Function.extend e a 0, Function.extend e b 0,
    fun z => Function.extend e (c z) 0, ?_⟩
  intro x y z
  rw [← hc x y z]
  symm
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · intro i hi
    simp [Function.extend_apply' _ _ _ hi]
  · intro i
    simp only [e.injective.extend_apply]

variable {K H V E : Type} [AddCommGroup K] [AddCommGroup H]
  [DecidableEq K] [DecidableEq H] [DecidableEq V] [DecidableEq E]

def chartTensor (h : V → K × H) (x : (K × H) × E) (y : V × E) (z : K × V) : ℤ :=
  if x.1 = h z.2 + (z.1, 0) ∧ y.1 = z.2 ∧ x.2 = y.2 then 1 else 0

variable [Fintype K] [Fintype H] [Fintype V] [Fintype E]

theorem chartRank (h : V → K × H) {q r : ℕ}
    (hm : Submission.MMIntBilinear (card K) q (card E) r)
    (hv : card V ≤ card H * q) :
    Cheap (chartTensor (E := E) h) (2 * card H * r) := by
  by_cases hq : q = 0
  · have : IsEmpty V := card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (by simpa [hq] using hv))
    exact ⟨1, by decide, 0, 0, 0, fun _ y _ => isEmptyElim y.1⟩
  obtain ⟨I, _, level, code, hI, hlevel⟩ :=
    chartBlocks (fun v => (h v).2) (Nat.pos_of_ne_zero hq) hv
  classical
  obtain ⟨D, hD, a, b, c, hm⟩ := hm
  let row := equivFin K
  let inner := equivFin E
  let A (i : I × Fin r) (x : (K × H) × E) : ℤ :=
    if x.1.2 = level i.1 then a i.2 (row x.1.1, inner x.2) else 0
  let B (i : I × Fin r) (y : V × E) : ℤ :=
    if (code y.1).1 = i.1 then b i.2 (inner y.2, (code y.1).2) else 0
  let C (z : K × V) (i : I × Fin r) : ℤ :=
    if i.1 = (code z.2).1 then c i.2 (row ((h z.2).1 + z.1), (code z.2).2) else 0
  refine chartBound (by rw [card_prod, card_fin]; exact Nat.mul_le_mul_right r hI) hD A B C ?_
  intro x y z
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (code z.2).1]
  · have hinj : (code y.1).1 = (code z.2).1 ∧ (code y.1).2 = (code z.2).2 ↔ y.1 = z.2 :=
      Prod.ext_iff.symm.trans code.injective.eq_iff
    simp only [A, B, C, hlevel, if_true, ite_mul, mul_ite, zero_mul, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    simp_rw [mul_comm (c _ _), hm]
    simp only [chartTensor, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero,
      Equiv.apply_eq_iff_eq]
    split_ifs <;> simp_all
  · intro i _ hi
    simp [C, hi]
  · simp

end Boost.Offset
