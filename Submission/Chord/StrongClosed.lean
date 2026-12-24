/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Tests
import Mathlib.Topology.Instances.Matrix

noncomputable section
open scoped Classical Matrix
namespace Boost.Chord
open Set

private theorem test_closed {W : Type} [TopologicalSpace W]
    {G : W → Matrix (Fin 3) (Fin 3) ℝ} {v : W → ℝ}
    (hg : Continuous G) (hv : Continuous v) :
    IsClosed {x | test (G x) (v x)} := by
  simp only [test, ofPred_forall]
  apply isClosed_iInter
  intro h
  apply isClosed_iInter
  intro _
  have hm : Continuous (fun x => (cols h)ᵀ * (G x).adjugate * cols h) :=
    (continuous_const.matrix_mul hg.matrix_adjugate).matrix_mul continuous_const
  have hd : Continuous (fun x => dual (G x) h) := by
    unfold dual moment
    apply Continuous.div_const
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (hm.matrix_elem i j).mul continuous_const
  exact isClosed_le (hg.matrix_det.pow 3) (((continuous_const.mul hv).mul (hd.pow 2)).pow 2)

theorem strong_closed (x y z a b c : ℝ) :
    IsClosed {u : ℝ × ℝ | ∃ p q : ℝ, 0 ≤ p ∧ p ≤ x ∧ 0 ≤ q ∧ q ≤ y ∧
      p + q + z ≤ 2 ∧ (1-u.1)*q^2 + u.1*p^2 = u.1*(1-u.1)*z^2 + u.2^2 ∧
      test (lengths a b c (p^2) (q^2) (z^2)) (2 - (p + q + z))} := by
  let K := ↥(Icc 0 x) × ↥(Icc 0 y)
  let S := {v : (ℝ × ℝ) × K | (v.2.1 : ℝ) + (v.2.2 : ℝ) + z ≤ 2 ∧
    (1-v.1.1)*(v.2.2 : ℝ)^2 + v.1.1*(v.2.1 : ℝ)^2 = v.1.1*(1-v.1.1)*z^2 + v.1.2^2 ∧
    test (lengths a b c ((v.2.1 : ℝ)^2) ((v.2.2 : ℝ)^2) (z^2))
      (2 - ((v.2.1 : ℝ) + (v.2.2 : ℝ) + z))}
  have hS : IsClosed S := by
    unfold S K
    apply IsClosed.inter
    · exact isClosed_le (f := fun v : (ℝ × ℝ) × K => (v.2.1 : ℝ) + (v.2.2 : ℝ) + z)
        (g := fun _ => 2) (by unfold K; fun_prop) continuous_const
    apply IsClosed.inter
    · apply isClosed_eq <;> fun_prop
    apply test_closed
    · apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;> simp [lengths] <;> fun_prop
    · fun_prop
  convert isClosedMap_fst_of_compactSpace S hS using 1
  ext u
  constructor
  · rintro ⟨p, q, hp, hpx, hq, hqy, hw, he⟩
    exact ⟨(u, ⟨p, hp, hpx⟩, ⟨q, hq, hqy⟩), ⟨hw, he⟩, rfl⟩
  · rintro ⟨⟨v, p, q⟩, ⟨hw, he⟩, rfl⟩
    exact ⟨p, q, p.property.1, p.property.2, q.property.1, q.property.2, hw, he⟩

end Boost.Chord
