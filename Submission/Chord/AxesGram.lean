/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.AxesCone

noncomputable section
open OAI.HyperbolicObstruction
open scoped Matrix Classical

namespace Boost.Chord.Axes

variable {X : Type} [MetricSpace X] {T : ConeData X} {P : X → Prop} {o a b c x y : X}
  {r s : Coords}

private def polar (o x y : X) := (dist o x ^ 2 + dist o y ^ 2 - dist x y ^ 2) / 2

private theorem polar_comm (o x y : X) : polar o x y = polar o y x := by
  unfold polar
  rw [dist_comm x y, add_comm]

private theorem polar_affine (ho : P o) (hx : P x) (hy : Represents T P o a b c s y) :
    polar o x y = s 0 * polar o x a + s 1 * polar o x b + s 2 * polar o x c := by
  simp only [polar, T.dist_sq, hy.2 x hx, hy.2 o ho, T.pairing_comm x o, T.pairing_self]
  ring

private theorem polar_repr (ho : P o) (ha : P a) (hb : P b) (hc : P c)
    (hx : Represents T P o a b c r x) (hy : Represents T P o a b c s y) :
    polar o x y = r ⬝ᵥ (data o a b c) *ᵥ s := by
  rw [polar_comm, polar_affine ho hy.1 hx, polar_comm o y a, polar_comm o y b, polar_comm o y c,
    polar_affine ho ha hy, polar_affine ho hb hy, polar_affine ho hc hy]
  simp [polar, data, lengths, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    dist_comm b a, dist_comm a c, dist_comm c b]
  ring

private theorem repr_dist (ho : P o) (ha : P a) (hb : P b) (hc : P c)
    (hx : Represents T P o a b c r x) (hy : Represents T P o a b c s y) :
    dist x y ^ 2 = (r - s) ⬝ᵥ (data o a b c) *ᵥ (r - s) := by
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    ← polar_repr ho ha hb hc hx hx, ← polar_repr ho ha hb hc hx hy,
    ← polar_repr ho ha hb hc hy hx, ← polar_repr ho ha hb hc hy hy, polar_comm o y x]
  simp only [polar, dist_self]
  ring

private theorem repr_eq (ho : P o) (ha : P a) (hb : P b) (hc : P c)
    (hx : Represents T P o a b c r x) (hy : Represents T P o a b c r y) : x = y := by
  simpa using repr_dist ho ha hb hc hx hy

theorem cone_chart (ho : P o) (ha : P a) (hb : P b) (hc : P c)
    (hrep : ∀ r : Coords, 0 ≤ r 2 → ∃ y, Represents T P o a b c r y) :
    ∃ F : Coords → X, F 0 = o ∧ F ![1,0,0] = a ∧ F ![0,1,0] = b ∧ F ![0,0,1] = c ∧
      ∀ r s, 0 ≤ r 2 → 0 ≤ s 2 → dist (F r) (F s) ^ 2 =
        (r - s) ⬝ᵥ (data o a b c) *ᵥ (r - s) := by
  let F (r : Coords) := if hr : 0 ≤ r 2 then (hrep r hr).choose else o
  have hf (r : Coords) (hr : 0 ≤ r 2) : Represents T P o a b c r (F r) := by
    simpa only [F, dif_pos hr] using (hrep r hr).choose_spec
  refine ⟨F, ?_, ?_, ?_, ?_, fun r s hr hs => repr_dist ho ha hb hc (hf r hr) (hf s hs)⟩
  · exact repr_eq ho ha hb hc (hf 0 le_rfl) ⟨ho, by simp⟩
  · exact repr_eq ho ha hb hc (hf ![1,0,0] le_rfl) ⟨ha, by simp⟩
  · exact repr_eq ho ha hb hc (hf ![0,1,0] le_rfl) ⟨hb, by simp⟩
  · exact repr_eq ho ha hb hc (hf ![0,0,1] zero_le_one) ⟨hc, by simp⟩

end Boost.Chord.Axes
