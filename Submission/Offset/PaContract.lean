/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.PaBundles
import Submission.Boost.PairContraction

noncomputable section
open scoped Classical
open Finset ThreeSum.TernaryPairedPotential
namespace Boost.Offset

variable {p n d j u w s m g : ℕ} [Fact p.Prime]

namespace Pairs

abbrev Assignment (p m : ℕ) := ZMod p × (Fin m → ZMod p)

def residues (r : Assignment p m) : Fin m ⊕ Fin m → ZMod p :=
  Sum.elim r.2 (fun i => r.1 - r.2 i)

def passes (M : Menu p m d) (A : (Fin m ⊕ Fin m) → Fin d → ℤ) (a : Fin M.len) : Prop :=
  ∃ r : Assignment p m, Paired.event M A (residues r) a

theorem passes_card (M : Menu p m d) (A : (Fin m ⊕ Fin m) → Fin d → ℤ)
    (hb : ∀ i k, (A i k).natAbs ≤ g) (hdet : (2*m).factorial*g^(2*m) < p)
    (hw : 0 < rowWeight A) : p^m * (univ.filter (passes M A)).card ≤ 2*p*M.len := by
  let E (r : Assignment p m) := univ.filter (Paired.event M A (residues r))
  have hsub : univ.filter (passes M A) ⊆ univ.biUnion E := by
    intro a ha
    obtain ⟨r,hr⟩ := (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨r,mem_univ _,mem_filter.mpr ⟨mem_univ _,hr⟩⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p^m from Nat.pow_pos (Fact.out : p.Prime).pos)
  rw [← mul_assoc,← pow_add,← two_mul]
  calc
    _ ≤ p^(2*m) * ∑ r, (E r).card :=
      Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ _ : Assignment p m, 2*M.len := by
      rw [mul_sum]
      exact sum_le_sum fun r _ => Paired.event_card M A (residues r) hb hdet hw
    _ = _ := by
      rw [sum_const,smul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
      ac_rfl

theorem bundle_step {T : Trial n d} {H : Rows p ((u+w)*s) d} {G : Rows p j d}
    {M : Menu p m d} {a : Fin M.len} {b : Bundle p n (u*s) m}
    (h : b ∈ bundles T H (step G (M.row a)) m) :
    b ∈ bundles T H G m ∧ passes M (endpoints T b.2) a := by
  obtain ⟨hq,hr⟩ := mem_bundles.mp h
  constructor
  · refine mem_bundles.mpr ⟨hq,fun i => ?_⟩
    obtain ⟨hl,hr,hx,hh,hg⟩ := mem_records.mp (hr i)
    refine mem_records.mpr ⟨hl,hr,hx,hh,?_⟩
    funext k
    simpa only [Pi.add_apply,hash_step_init] using congrFun hg k.castSucc
  · let dot := fun v : Fin d → ℤ => ∑ k, M.row a k * (v k : ZMod p)
    let r : Assignment p m := (dot (T.U b.1.1),fun i => dot (T.L (b.2 i).1))
    have hd (i : Fin m) : dot (T.L (b.2 i).1) + dot (T.R (b.2 i).2) = dot (T.U b.1.1) := by
      simpa only [Pi.add_apply,hash_step_last] using
        congrFun (mem_records.mp (hr i)).2.2.2.2 (Fin.last j)
    have he (i : Fin m ⊕ Fin m) : dot (endpoints T b.2 i) = residues r i := by
      cases i with
      | inl i => rfl
      | inr i => exact eq_sub_of_add_eq' (hd i)
    exact ⟨r,fun i => he _⟩

end Pairs

open Pairs in
theorem potential_sum_le (T : Trial n d) (H : Rows p ((u+w)*s) d) (G : Rows p j d)
    (M : Menu p m d) (hb : T.Bounded g) (hdet : (2*m).factorial*g^(2*m) < p) :
    p^m * (∑ a, potential T H (step G (M.row a)) m) ≤ 2*p*M.len*potential T H G m := by
  let old := bundles T H G m
  let next := fun a => bundles T H (step G (M.row a)) m
  let wt := fun b : Bundle p n (u*s) m => rowWeight (endpoints T b.2)
  let test := fun b : Bundle p n (u*s) m => passes M (endpoints T b.2)
  have hin (a) (b) (h : b ∈ next a) : b ∈ old ∧ test b a := bundle_step (M := M) h
  have he (b) (h : b ∈ old) (hw : 0 < wt b) :
      p^m * (univ.filter (test b)).card ≤ 2*p*M.len :=
    passes_card M _ (endpoints_bounded hb h) hdet hw
  simp only [potential_eq]
  exact Paired.sum_candidates_le old next id Function.injective_id wt test hin (p^m) (2*p*M.len) he

theorem exists_good_step (T : Trial n d) (H : Rows p ((u+w)*s) d) (G : Rows p j d)
    (M : Menu p m d) (hb : T.Bounded g) (hdet : (2*m).factorial*g^(2*m) < p) :
    ∃ a, p^m * potential T H (step G (M.row a)) m ≤ 2*p*potential T H G m := by
  have h := potential_sum_le T H G M hb hdet
  rw [mul_sum] at h
  by_contra! hn
  have hpos : (univ : Finset (Fin M.len)).Nonempty := card_pos.mp (by simpa using M.pos)
  have hlt := (sum_lt_sum_of_nonempty hpos (fun a _ => hn a)).trans_le h
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at hlt
  exact ne_of_lt hlt (by ac_rfl)

end Boost.Offset
