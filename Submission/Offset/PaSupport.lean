/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.PaBasic

noncomputable section
open scoped Classical
open Finset ThreeSum.TernaryPairedPotential ThreeSum.TernaryPairedSupport
namespace Boost.Offset

variable {n d j p u w s m : ℕ}

private theorem tagged_weight_pos [Fact p.Prime] (L R : Fin m → Fin d → ℤ)
    (s t : Fin d) (hl : ∀ i, L i s = 1 ∧ L i t = 0) (hr : ∀ i, R i s = 0 ∧ R i t = 1)
    (hind : LinearIndependent (ZMod p) (taggedEndpoints (K := ZMod p)
      (fun i k => (L i k : ZMod p)) (fun i k => (R i k : ZMod p)))) :
    0 < rowWeight (Sum.elim L R) := by
  let A : (Fin m ⊕ Fin m) → Fin d → ZMod p := fun i k => (Sum.elim L R i k : ZMod p)
  let φ : (Fin d → ZMod p) →ₗ[ZMod p] (Fin d → ZMod p) × ZMod p × ZMod p :=
    LinearMap.id.prod ((LinearMap.proj s).prod (LinearMap.proj t))
  have he : φ ∘ A = taggedEndpoints (K := ZMod p)
      (fun i k => (L i k : ZMod p)) (fun i k => (R i k : ZMod p)) := by
    funext i
    change (A i,A i s,A i t) = _
    cases i with
    | inl i => simp [A,taggedEndpoints,(hl i).1,(hl i).2]
    | inr i => simp [A,taggedEndpoints,(hr i).1,(hr i).2]
  rw [← he] at hind
  exact rowWeight_pos_of_mod_independent _ (Int.castRingHom (ZMod p)) (hind.of_comp φ)

private theorem tuple_weight_zero [NeZero p] {T : Trial n d} {H : Rows p ((u+w)*s) d} {G : Rows p j d}
    {q : Request p n (u*s)} (hq : q ∈ requests p (u*s) T) (hzero : potential T H G m = 0)
    (e : Fin m → ↥(records T H G q)) :
    rowWeight (Sum.elim (fun i => T.L (e i).val.1) (fun i => T.R (e i).val.2)) = 0 := by
  unfold potential at hzero
  have hqzero := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hzero q hq
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hqzero e (mem_univ _)

theorem support_cap [Fact p.Prime] (T : Trial n d) (H : Rows p ((u+w)*s) d) (G : Rows p j d)
    (m : ℕ) (hu : Unique T H) (htags : T.Tags) (hmodes : T.Modes p) (hzero : potential T H G m = 0)
    (q : Request p n (u*s)) (hq : q ∈ requests p (u*s) T) :
    (support T H G q).card ≤ 2*p^m := by
  let P := ↥(records T H G q)
  let L : P → Fin d → ZMod p := fun r i => (T.L r.val.1 i : ZMod p)
  let R : P → Fin d → ZMod p := fun r i => (T.R r.val.2 i : ZMod p)
  let F := Matrix.mulVecLin H
  let mode : P → ℤ := fun r => T.l r.val.1 + T.r r.val.2
  have hrecord (r : P) := r.property
  have hl (r : P) := (mem_records.mp (hrecord r)).1
  have hr (r : P) := (mem_records.mp (hrecord r)).2.1
  have hroot (r : P) : F (L r + R r) = hash H (T.U q.1) := by
    rw [map_add]
    exact (mem_records.mp (hrecord r)).2.2.2.1
  have hmode (a b : P) (h : L a + R a = L b + R b) : mode a = mode b :=
    hmodes _ (hl a) _ (hr a) _ (hl b) _ (hr b) (congrFun h)
  have hhash (a b : P) (h : F (L a) = F (L b)) : mode a = mode b := by
    exact congrArg mode (Subtype.ext (records_inj hu a.property b.property h))
  have he : support T H G q = physicalSupport mode := by
    ext z
    simp only [support,physicalSupport,mem_image]
    constructor
    · rintro ⟨r,hr,h⟩
      exact ⟨⟨r,hr⟩,mem_univ _,h⟩
    · rintro ⟨r,_,h⟩
      exact ⟨r.val,r.property,h⟩
  rw [he]
  conv_rhs => rw [← ZMod.card p]
  apply physical_support_cap L R F _ mode m hroot hmode hhash
  intro e hind
  obtain ⟨s,t,htl,htr⟩ := htags
  have hpos := tagged_weight_pos (p := p) (fun i => T.L (e i).val.1)
    (fun i => T.R (e i).val.2) s t (fun i => htl _ (hl (e i))) (fun i => htr _ (hr (e i))) hind
  exact (Nat.ne_of_gt hpos) (tuple_weight_zero hq hzero e)

end Boost.Offset
