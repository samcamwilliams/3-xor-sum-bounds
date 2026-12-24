/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Plans

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell
open Offset

variable {G E : Type} [AddCommGroup G] [AddCommGroup E] {f d h t o J : ℕ}

theorem panel (B : Board G E f d h t o) (L : Flag h J) (b k v : ℕ)
    (hl : ∀ r, (Finset.univ.image (L.slot r)).card ≤ 2^(v*(J-r.val))) :
    ∃ (O : Type) (_ : Fintype O) (_ : Nonempty O), Nonempty (Panel B L b k O) ∧
      card O ≤ (J+1)^k*(o^k*2^(v*((b+1)*k+J))) := by
  let N := o^k*2^(v*((b+1)*k+J))
  have ho : 0 < o := (B.loc 0).1.pos
  have hN : 0 < N := by unfold N; positivity
  let _ : NeZero N := ⟨hN.ne'⟩
  have enc (a : Wrd (Fin (J+1)) k) : ∃ code : Trip G E k → Fin N,
      degree a ≤ (b+1)*k + J → ∀ u w, code w = code u ↔
        ∀ j, B.atSlot L (a j) (w j) = B.atSlot L (a j) (u j) := by
    by_cases ha : degree a ≤ (b+1)*k + J
    · let choices (j : Fin k) := (Finset.univ : Finset (Fin o)) ×ˢ
        (Finset.univ.image (L.slot (a j)))
      let slots := Fintype.piFinset choices
      have bound : card ↥slots ≤ card (Fin N) := by
        rw [Fintype.card_coe, Fintype.card_fin, Fintype.card_piFinset]
        calc
          _ ≤ ∏ j : Fin k, o * 2^(v*(J-(a j).val)) := by
            apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
            intro j _
            simp only [choices, Finset.card_product, Finset.card_univ, Fintype.card_fin]
            exact Nat.mul_le_mul_left _ (hl (a j))
          _ = o^k * 2^(v*degree a) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, degree]
          _ ≤ N := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
            (Nat.mul_le_mul_left v ha))
      obtain ⟨embed⟩ := Function.Embedding.nonempty_of_card_le bound
      let record (u : Trip G E k) : ↥slots :=
        ⟨fun j => B.atSlot L (a j) (u j), Fintype.mem_piFinset.mpr fun j =>
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _
            (Finset.mem_univ (B.loc (u j)).2)⟩⟩
      refine ⟨fun u => embed (record u), fun _ u w => ?_⟩
      rw [embed.injective.eq_iff, Subtype.ext_iff, funext_iff]
    · exact ⟨fun _ => 0, fun h => (ha h).elim⟩
  choose code spec using enc
  refine ⟨Wrd (Fin (J+1)) k × Fin N, inferInstance, inferInstance,
    ⟨⟨fun w z => code z.1 w = z.2, fun a u => (a, code a u), spec⟩⟩, ?_⟩
  simp [Wrd, N]

end Boost.Shell
