/- Modified from openai/math for Lean 4.33.1 and this proof. -/
import Mathlib.Order.Antisymmetrization
import Mathlib.RingTheory.Congruence.Defs
import Submission.OAI.LinearAlgebra.TensorSpectrum.AdditiveCone.Encoding
import Submission.OAI.LinearAlgebra.TensorSpectrum.Multiplicative.Character
import Submission.OAI.LinearAlgebra.SpectralBooks.Spectrum

/-! # A spectral point from absence of additive compression

We apply the compact state-space construction with a zero detector to the
antisymmetrization of the preorder. Pulling the resulting character back
along the quotient map gives a point of the normalized spectrum.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- A bounded Strassen preorder which cannot absorb a positive scalar into an
additive catalyst admits a normalized monotone semiring homomorphism. -/
theorem spectralPoint_of_no_compression {S : Type*} [CommSemiring S] [Preorder S]
    (R : S → ℕ) (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c d : S, a ≤ b → c ≤ d → a + c ≤ b + d)
    (hmul : ∀ z a b : S, a ≤ b → z * a ≤ z * b)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hno : ∀ (D : S) (m : ℕ), 0 < m → ¬ D + (m : S) ≤ D) :
    (normalizedSpectrum ((· ≤ ·) : S → S → Prop)).Nonempty := by
  have mul_mono {a b c d : S} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
    (hmul a c d hcd).trans (by simpa only [mul_comm d] using hmul d a b hab)
  let q : RingCon S :=
    { toSetoid := AntisymmRel.setoid S (· ≤ ·)
      add' := fun h k => ⟨hadd _ _ _ _ h.1 k.1, hadd _ _ _ _ h.2 k.2⟩
      mul' := fun h k => ⟨mul_mono h.1 k.1, mul_mono h.2 k.2⟩ }
  let : PartialOrder q.Quotient := (inferInstance : PartialOrder (Antisymmetrization S (· ≤ ·)))
  have mono : Monotone q.mk' := fun _ _ h => h
  have add' : ∀ a b c : q.Quotient, a ≤ b → a + c ≤ b + c :=
    fun a b c => Quotient.inductionOn₃ a b c fun x y z h => hadd x y z z h le_rfl
  have mul' : ∀ z : q.Quotient, Monotone (fun x => z * x) :=
    fun z a b => Quotient.inductionOn₃ z a b fun x y w => hmul x y w
  have zero' : ∀ a : q.Quotient, 0 ≤ a :=
    fun a => Quotient.inductionOn a fun x => mono (hzero x)
  have unit' : ∀ a : q.Quotient, a ≠ 0 → 1 ≤ a := by
    intro a ha
    obtain ⟨x, rfl⟩ := q.mk'_surjective a
    exact mono (hunit x (fun e => ha (by simp [e])))
  have bound' : ∀ a : q.Quotient, ∃ n : ℕ, a ≤ (n : q.Quotient) := by
    intro a
    obtain ⟨x, rfl⟩ := q.mk'_surjective a
    exact ⟨R x, by simpa only [map_natCast] using mono (hbound x)⟩
  choose B hB using bound'
  have hstates : (TensorSpectrum.stateSet (0 : q.Quotient) 0).Nonempty := by
    by_contra hempty
    obtain ⟨m, hm, D, _, hg⟩ := TensorSpectrum.catalyst_of_no_state
      0 0 B add' zero' hB (Set.not_nonempty_iff_eq_empty.mp hempty)
    obtain ⟨d, rfl⟩ := q.mk'_surjective D
    simp only [Nat.cast_zero, zero_mul, add_zero] at hg
    exact hno d m hm hg
  obtain ⟨f, hf, _⟩ := TensorSpectrum.exists_nnreal_character_of_nonempty_stateSet
    0 0 B zero' unit' hB mul' hstates
  let g := f.comp q.mk'
  exact ⟨g, map_zero g, map_one g, map_add g, map_mul g, fun _ _ h => hf (mono h)⟩

end SpectralBooks
end LinearAlgebra
end OAI
