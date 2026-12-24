/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.PaDefs

noncomputable section
open scoped Classical
open Finset ThreeSum.TernaryPairedPotential
namespace Boost.Offset

variable {p n d j u w s m g : ℕ} {T : Trial n d} {H : Rows p ((u+w)*s) d}
  {G : Rows p j d} {q : Request p n (u*s)}

theorem mem_records {r : Record n} : r ∈ records T H G q ↔
    r.1 ∈ T.Ls ∧ r.2 ∈ T.Rs ∧ pref (hash H (T.L r.1)) = q.2 ∧
    hash H (T.L r.1) + hash H (T.R r.2) = hash H (T.U q.1) ∧
    hash G (T.L r.1) + hash G (T.R r.2) = hash G (T.U q.1) := by
  simp only [records, mem_filter, mem_univ, true_and]

theorem records_inj (hu : Unique T H) {a b : Record n}
    (ha : a ∈ records T H G q) (hb : b ∈ records T H G q)
    (he : hash H (T.L a.1) = hash H (T.L b.1)) : a = b := by
  obtain ⟨hal,har,_,ha',_⟩ := mem_records.mp ha
  obtain ⟨hbl,hbr,_,hb',_⟩ := mem_records.mp hb
  rw [he] at ha'
  exact Prod.ext (hu.1 hal hbl he) (hu.2.1 har hbr (add_left_cancel (ha'.trans hb'.symm)))

variable [NeZero p]

theorem mem_requests {x : ℕ} {q : Request p n x} : q ∈ requests p x T ↔ q.1 ∈ T.Us := by
  simp only [requests, mem_filter, mem_univ, true_and]

theorem requests_card (p x : ℕ) [NeZero p] (T : Trial n d) :
    (requests p x T).card ≤ n*p^x := by
  simpa only [Request, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
    using card_le_univ (requests p x T)

theorem records_card (hu : Unique T H) (G : Rows p j d) (q : Request p n (u*s)) :
    (records T H G q).card ≤ p^(w*s) := by
  let f := fun r : Record n => suff (hash H (T.L r.1))
  have hf : Set.InjOn f ↑(records T H G q) := by
    intro a ha b hb he
    exact records_inj hu ha hb (hash_eq_iff.mpr
      ⟨(mem_records.mp ha).2.2.1.trans (mem_records.mp hb).2.2.1.symm,he⟩)
  rw [← card_image_of_injOn hf]
  simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using
    card_le_univ ((records T H G q).image f)

theorem potential_initial (T : Trial n d) (H : Rows p ((u+w)*s) d) (G : Rows p j d)
    (m g : ℕ) (hb : T.Bounded g) (hu : Unique T H) :
    potential T H G m ≤ n*p^(u*s)*(p^(w*s))^m*d^(2*m)*((2*m).factorial*g^(2*m))^2 := by
  let W := d^(2*m)*((2*m).factorial*g^(2*m))^2
  unfold potential
  calc
    _ ≤ ∑ _ ∈ requests p (u*s) T, (p^(w*s))^m * W := by
      apply sum_le_sum
      intro q _
      calc
        _ ≤ ∑ _ : Fin m → ↥(records T H G q), W := by
          apply sum_le_sum
          intro e _
          let A := Sum.elim (fun i => T.L (e i).val.1) (fun i => T.R (e i).val.2)
          have h : ∀ i k, (A i k).natAbs ≤ g := by
            intro i k
            cases i with
            | inl i => exact hb.1 _ (mem_records.mp (e i).property).1 k
            | inr i => exact hb.2 _ (mem_records.mp (e i).property).2.1 k
          simpa only [Fintype.card_sum,Fintype.card_fin,two_mul,W] using rowWeight_le A g h
        _ ≤ _ := by
          rw [sum_const,card_univ,smul_eq_mul,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (records_card hu G q) _)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,← mul_assoc]
      unfold W
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (requests_card p (u*s) T)))

end Boost.Offset
