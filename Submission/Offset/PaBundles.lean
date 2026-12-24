/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.PaBasic

noncomputable section
open scoped Classical
open Finset ThreeSum.TernaryPairedPotential
namespace Boost.Offset

variable {n d j p u w s m g : ℕ} [NeZero p]

namespace Pairs

abbrev Bundle (p n x m : ℕ) := Request p n x × (Fin m → Record n)

def bundles (T : Trial n d) (H : Rows p ((u+w)*s) d) (G : Rows p j d) (m : ℕ) : Finset (Bundle p n (u*s) m) :=
  univ.filter fun b => b.1 ∈ requests p (u*s) T ∧ ∀ i, b.2 i ∈ records T H G b.1

def endpoints (T : Trial n d) (e : Fin m → Record n) : (Fin m ⊕ Fin m) → Fin d → ℤ :=
  Sum.elim (fun i => T.L (e i).1) (fun i => T.R (e i).2)

theorem mem_bundles {T : Trial n d} {H : Rows p ((u+w)*s) d} {G : Rows p j d} {b : Bundle p n (u*s) m} :
    b ∈ bundles T H G m ↔ b.1 ∈ requests p (u*s) T ∧ ∀ i, b.2 i ∈ records T H G b.1 := by
  simp only [bundles,mem_filter,mem_univ,true_and]

theorem potential_eq (T : Trial n d) (H : Rows p ((u+w)*s) d) (G : Rows p j d) (m : ℕ) :
    potential T H G m = ∑ b ∈ bundles T H G m, rowWeight (endpoints T b.2) := by
  calc
    _ = ∑ q ∈ requests p (u*s) T, ∑ e : Fin m → Record n,
        if ∀ i, e i ∈ records T H G q then rowWeight (endpoints T e) else 0 := by
      unfold potential
      apply sum_congr rfl
      intro q _
      rw [← sum_filter]
      apply sum_bij (fun e _ i => (e i).val)
      · exact fun e _ => mem_filter.mpr ⟨mem_univ _,fun i => (e i).property⟩
      · intro e _ f _ he
        exact funext fun i => Subtype.ext (congrFun he i)
      · intro e he
        exact ⟨fun i => ⟨e i,(mem_filter.mp he).2 i⟩,mem_univ _,rfl⟩
      · exact fun _ _ => rfl
    _ = _ := by
      rw [bundles,sum_filter,Fintype.sum_prod_type]
      have hu : (univ.filter fun q => q ∈ requests p (u*s) T) = requests p (u*s) T := by ext; simp
      conv_lhs => rw [← hu,sum_filter]
      apply sum_congr rfl
      intro q _
      by_cases h : q ∈ requests p (u*s) T <;> simp [h]

theorem endpoints_bounded {T : Trial n d} {H : Rows p ((u+w)*s) d} {G : Rows p j d}
    {b : Bundle p n (u*s) m} (hb : T.Bounded g) (h : b ∈ bundles T H G m) :
    ∀ i k, (endpoints T b.2 i k).natAbs ≤ g := by
  intro i k
  cases i with
  | inl i => exact hb.1 _ (mem_records.mp ((mem_bundles.mp h).2 i)).1 k
  | inr i => exact hb.2 _ (mem_records.mp ((mem_bundles.mp h).2 i)).2.1 k

end Pairs
end Boost.Offset
