/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.IsolateDefs
import Submission.Boost.Batch

noncomputable section
open scoped Classical
open Finset ThreeSum.TernaryPairedPotential
namespace Boost.Offset

def splitHash (p u w s : ℕ) : (Fin ((u+w)*s) → ZMod p) ≃+
    (Fin (u*s) → ZMod p) × (Fin (w*s) → ZMod p) where
  toEquiv := ((finSumFinEquiv.trans (finCongr (Nat.add_mul u w s).symm)).symm.arrowCongr
    (Equiv.refl (ZMod p))).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  map_add' _ _ := rfl

variable {p n d j u w s m : ℕ}

def pref (v : Fin ((u+w)*s) → ZMod p) := (splitHash p u w s v).1
def suff (v : Fin ((u+w)*s) → ZMod p) := (splitHash p u w s v).2

theorem hash_eq_iff {v v' : Fin ((u+w)*s) → ZMod p} :
    v = v' ↔ pref v = pref v' ∧ suff v = suff v' :=
  ⟨fun h => ⟨congrArg pref h, congrArg suff h⟩, fun h =>
    (splitHash p u w s).injective (Prod.ext h.1 h.2)⟩

theorem pref_add (v v' : Fin ((u+w)*s) → ZMod p) : pref (v+v') = pref v + pref v' := rfl
theorem suff_add (v v' : Fin ((u+w)*s) → ZMod p) : suff (v+v') = suff v + suff v' := rfl

abbrev Request (p n x : ℕ) := Fin n × (Fin x → ZMod p)
abbrev Record (n : ℕ) := Fin n × Fin n

def requests (p x : ℕ) [NeZero p] (T : Trial n d) : Finset (Request p n x) :=
  univ.filter fun q => q.1 ∈ T.Us

variable [NeZero p] (T : Trial n d) (H : Rows p ((u+w)*s) d) (G : Rows p j d)

def records (q : Request p n (u*s)) : Finset (Record n) :=
  univ.filter fun r => r.1 ∈ T.Ls ∧ r.2 ∈ T.Rs ∧ pref (hash H (T.L r.1)) = q.2 ∧
    hash H (T.L r.1) + hash H (T.R r.2) = hash H (T.U q.1) ∧
    hash G (T.L r.1) + hash G (T.R r.2) = hash G (T.U q.1)

def support (q : Request p n (u*s)) :=
  (records T H G q).image fun r => T.l r.1 + T.r r.2

def potential (m : ℕ) : ℕ :=
  ∑ q ∈ requests p (u*s) T, ∑ e : Fin m → ↥(records T H G q),
    rowWeight (Sum.elim (fun i => T.L (e i).val.1) (fun i => T.R (e i).val.2))

def channel (q : Request p n (u*s)) (f g : Fin n → ℤ) : ℤ :=
  ∑ r ∈ records T H G q, f r.1 * g r.2

def answers {len : ℕ} (q : Request p n (u*s)) (f g : Fin len → Fin n → ℤ) :=
  Val.tab fun a => .num (channel T H G q (f a) (g a))

abbrev ReqIdx {I : Type} (p : ℕ) [NeZero p] {n d : I → ℕ} (x : I → ℕ)
    (T : ∀ i, Trial (n i) (d i)) := Σ i, ↥(requests p (x i) (T i))

def BatchOK (p g u w c : ℕ) [Fact p.Prime] (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ {I : Type} {n d j s t len : I → ℕ} {e : I → Val} (T : ∀ i, Trial (n i) (d i))
    (H : ∀ i, Rows p ((u+w)*s i) (d i)) (G : ∀ i, Rows p (j i) (d i))
    (f h : ∀ i, Fin (len i) → Fin (n i) → ℤ) (post : ∀ i, Request p (n i) (u*s i) → ℤ),
  Ready n d e T → MatrixOK n d e (fun i => (u+w)*s i) H → MatrixOK n d e j G →
  Short n s → FastN n e s → (∀ i, j i ≤ c*s i) →
  (∀ i, P (n i) (d i) ((u+w)*s i) (s i) (t i)) →
  (∀ i, Regular (T i) p g) → (∀ i, Unique (T i) (H i)) →
  Slow n len → FastN n e len → Weights n len e f → Weights n len e h →
  FastZ (n ∘ Sigma.fst) (fun a : ReqIdx p (fun i => u*s i) T =>
    .pair (ext e n ⟨a.1,a.2.val.1⟩) (answers (T a.1) (H a.1) (G a.1) a.2.val (f a.1) (h a.1)))
    (fun a => post a.1 a.2.val) →
  Can n e t (fun i => .num (∑ q ∈ requests p (u*s i) (T i), post i q))

end Boost.Offset
