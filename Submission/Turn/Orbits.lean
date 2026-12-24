/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Turn.Defs
import Mathlib.GroupTheory.GroupAction.Quotient

namespace Boost.Turn

open Fintype (card)

theorem Rotor.reps_of_area {f d h r : ℕ} (P : Rotor f d h)
    (ha : (∑ x, P.area x) ≤ r * 7^h) : P.reps r := by
  classical
  let _ : AddAction (Septs h) (Body f d) :=
    { vadd := P.run, add_vadd := P.add, zero_vadd := P.zero }
  let fixedFintype : ∀ x : Septs h, Fintype (AddAction.fixedBy (Body f d) x) :=
    fun _ => inferInstance
  have fixed_le (x : Septs h) : card (AddAction.fixedBy (Body f d) x) ≤ P.area x := by
    have mem (w : AddAction.fixedBy (Body f d) x) : w.val ∈ P.compat x := by
      have hw : P.run x w.val = w.val := AddAction.mem_fixedBy.mp w.property
      exact Finset.mem_image.mpr ⟨w.val, Finset.mem_univ _, by rw [hw]⟩
    unfold Rotor.area
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun w => ⟨w.val, mem w⟩)
      (fun _ _ he => Subtype.ext (congrArg (fun z : P.compat x => z.val) he))
  let rel := AddAction.orbitRel (Septs h) (Body f d)
  have bound : card (Quotient rel) ≤ card (Fin r) := by
    rw [Fintype.card_fin]
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Septs h))
    rw [← AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup, septs_card]
    exact (Finset.sum_le_sum fun x _ => fixed_le x).trans ha
  obtain ⟨idx⟩ := Function.Embedding.nonempty_of_card_le bound
  refine ⟨Function.extend idx Quotient.out (fun _ => 0), fun w => ?_⟩
  let q := Quotient.mk rel w
  refine ⟨idx q, ?_⟩
  rw [idx.injective.extend_apply]
  exact AddAction.mem_orbit_iff.mp (AddAction.orbitRel_apply.mp
    (Quotient.exact q.out_eq.symm))

end Boost.Turn
