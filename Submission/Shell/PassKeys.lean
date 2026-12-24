/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.PassMath

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell.PassBuild
open Joint Offset Tensor Strip

variable {p : ℕ} [Fact p.Prime] {I : Type} {n a c t j : I → ℕ} {e : I → Val}
  {X Y Z : I → Type} [∀ i, Fintype (Y i)] [∀ i, Fintype (Z i)]
  {fy : Bag Y} {fz : Bag Z}

structure Keyed (n : I → ℕ) (e : I → Val) (t : I → ℕ) (f : Bag Y) (k : ∀ i, Y i → ℕ) : Prop where
  rows : Listed n e t Y f
  fast : FastN (n ∘ Sigma.fst) (withRow e f) (fun q => k q.1 q.2)
  poly : Poly (n ∘ Sigma.fst) (fun q : Σ i, Y i => k q.1 q.2)

theorem countPairs {ky : ∀ i, Y i → ℕ} {kz : ∀ i, Z i → ℕ}
    (hy : Keyed n e t fy ky) (hz : Keyed n e t fz kz) :
    Can n e t (fun i => .nat (card {q : Y i × Z i // ky i q.1 = kz i q.2})) := by
  let w := fun i (_ : Y i) => (1 : ℤ)
  let env := fun i => Val.pair (e i) (histogram (ky i) (w i))
  have build := hy.rows.hist ky w hy.fast hy.poly (FastZ.const 1)
  have he : Fast n env e := Can.fst ..
  have back : Fast (n ∘ Sigma.fst) (withRow env fz) (withRow e fz) :=
    Fast.pair (Fast.fst (Can.fst ..)) (Can.snd ..)
  have table : Fast (n ∘ Sigma.fst) (withRow env fz)
      (fun q => histogram (ky q.1) (w q.1)) := Fast.snd (Can.fst ..)
  refine serial (keep build) (((hz.rows.change he).sum
    (fun i z => ∑ y, if ky i y = kz i z then (1 : ℤ) else 0)
    (Fast.read table (Fast.comp back hz.fast) hz.poly)).congr ?_)
  intro i
  unfold Val.nat
  rw [Fintype.card_subtype, ← Finset.sum_boole, Fintype.sum_prod_type, Finset.sum_comm]

theorem front_fast (sc : Short n c) (sj : Short n j) (fj : FastN n e j)
    (le : ∀ i, j i ≤ c i) {z : ∀ i, Vec p (c i)} (fz : FastV n e z) :
    FastV n e (fun i => front (j i) (z i)) := by
  let u := (Sigma.fst : Idx j → I)
  let k (q : Idx j) : Fin (c (u q)) := ⟨q.2.val, lt_of_lt_of_le q.2.isLt (le q.1)⟩
  have fu : FastV (n ∘ u) (ext e j) (s := c ∘ u) (fun q => z (u q)) := Fast.extend fz j
  apply FastV.tab fj sj.slow
  apply (fu.get k FastN.idx (sc.poly.comp u)).congr
  intro q
  simp only [front, dif_pos (lt_of_lt_of_le q.2.isLt (le q.1))]
  rfl

set_option maxHeartbeats 800000 in
theorem prepare (D : ∀ i, Pass (X i) (Y i) (Z i) p (a i) (c i))
    (sa : Short n a) (fa : FastN n e a) (sc : Short n c)
    (hy : Listed n e t Y fy) (hz : Listed n e t Z fz)
    (fkl : FastN (n ∘ Sigma.fst) (withRow e fy) (fun z => (D z.1).kl z.2))
    (pkl : Poly (n ∘ Sigma.fst) (fun z : Σ i, Y i => (D z.1).kl z.2))
    (fkr : FastN (n ∘ Sigma.fst) (withRow e fz) (fun z => (D z.1).kr z.2))
    (pkr : Poly (n ∘ Sigma.fst) (fun z : Σ i, Z i => (D z.1).kr z.2))
    (fvl : FastV (n ∘ Sigma.fst) (withRow e fy) (fun z => (D z.1).vl z.2))
    (fvr : FastV (n ∘ Sigma.fst) (withRow e fz) (fun z => (D z.1).vr z.2))
    (fdl : FastV (n ∘ Sigma.fst) (withRow e fy) (fun z => (D z.1).dl z.2))
    (fdr : FastV (n ∘ Sigma.fst) (withRow e fz) (fun z => (D z.1).dr z.2))
    (J : Type) (u : J → I) {env : J → Val} {len : J → ℕ} (R : ∀ z, Rows p (len z) (a (u z)))
    (he : Fast (n ∘ u) env (e ∘ u)) (hr : MatrixOK (n ∘ u) (a ∘ u) env len R)
    (le : ∀ z, len z ≤ c (u z)) :
    Keyed (n ∘ u) env (t ∘ u) (fun z => fy (u z)) (fun z => lhs (D (u z)) (R z)) ∧
    Keyed (n ∘ u) env (t ∘ u) (fun z => fz (u z)) (fun z => rhs (D (u z)) (R z)) := by
  let L := Σ z : J, Y (u z)
  let H := Σ z : J, Z (u z)
  let l := (Sigma.fst : L → J)
  let r := (Sigma.fst : H → J)
  let pl : L → Σ i, Y i := fun q => ⟨u q.1,q.2⟩
  let pr : H → Σ i, Z i := fun q => ⟨u q.1,q.2⟩
  let el := withRow env (X := fun z => Y (u z)) (fun z => fy (u z))
  let er := withRow env (X := fun z => Z (u z)) (fun z => fz (u z))
  have hl : Fast ((n ∘ u) ∘ l) el (env ∘ l) := Can.fst ..
  have hh : Fast ((n ∘ u) ∘ r) er (env ∘ r) := Can.fst ..
  have bl : Fast ((n ∘ u) ∘ l) el (withRow e fy ∘ pl) := Fast.pair (pullFast l hl he) (Can.snd ..)
  have br : Fast ((n ∘ u) ∘ r) er (withRow e fz ∘ pr) := Fast.pair (pullFast r hh he) (Can.snd ..)
  have ml := hr.pull l hl
  have mr := hr.pull r hh
  have vl : FastV ((n ∘ u) ∘ l) el (fun q => (D (u (l q))).vl q.2) := pullFast pl bl fvl
  have vr : FastV ((n ∘ u) ∘ r) er (fun q => (D (u (r q))).vr q.2) := pullFast pr br fvr
  have left := front_fast (sc.comp (u ∘ l)) ml.short ml.len (fun q => le (l q)) vl
  have right := front_fast (sc.comp (u ∘ r)) mr.short mr.len (fun q => le (r q)) vr
  have hash := BasisSearch.push_fast (sa.comp (u ∘ l)) (pullFast (u ∘ l) (Fast.fst bl) fa) ml
    (fun q => (D (u (l q))).dl q.2) (pullFast pl bl fdl)
  have hashR := BasisSearch.push_fast (sa.comp (u ∘ r)) (pullFast (u ∘ r) (Fast.fst br) fa) mr
    (fun q => (D (u (r q))).dr q.2) (pullFast pr br fdr)
  have valueR := FastV.sub mr.short mr.len right hashR
  have value := FastV.sub ml.short ml.len left hash
  exact ⟨⟨hy.pull u he, Join.code_fast (pullFast pl bl fkl) (Radix.code_fast ml.short ml.len value),
    Join.code_poly (pkl.comp pl) (Radix.code_poly ml.short
      (fun q => front (len (l q)) ((D (u (l q))).vl q.2) - push (R (l q)) ((D (u (l q))).dl q.2)))⟩,
    ⟨hz.pull u he, Join.code_fast (pullFast pr br fkr) (Radix.code_fast mr.short mr.len valueR),
    Join.code_poly (pkr.comp pr) (Radix.code_poly mr.short
      (fun q => front (len (r q)) ((D (u (r q))).vr q.2) - push (R (r q)) ((D (u (r q))).dr q.2)))⟩⟩

variable {A : Type} [Fintype A]

def copies (a : I → ℕ) (A : Type) [Fintype A] (f : Bag Y) :
    Bag (fun i => Y i × Fin (a i) × A) :=
  fun i y => .pair (f i y.1) (.pair (.nat y.2.1.val) (item y.2.2))

theorem listedCopies (A : Type) [Fintype A] (sa : Short n a) (fa : FastN n e a)
    (hy : Listed n e t Y fy) : Listed n e t _ (copies a A fy) := by
  have letters : Listed n e (fun _ => card A) (fun _ => A) (fun _ x => item x) := by
    apply (Listed.fin (.const (card A)) (FastN.const (card A))).map
      (fun _ => (Fintype.equivFin A).symm)
    apply (Can.snd ..).congr
    intro q
    simp [item,enc]
  have tags := (Listed.fin sa.poly fa).prod letters
  apply (hy.prod tags).mono
  have slow : Slow n (fun i => a i + sizeOfBag (fun j => Fin (a j)) i * card A) := by
    simpa only [sizeOfBag,Fintype.card_fin] using sa.slow.add (sa.slow.mul (.const (card A)))
  refine Within.add (f := t) (g := fun i => sizeOfBag Y i *
    (a i + sizeOfBag (fun j => Fin (a j)) i * card A)) (.of_le fun _ => le_rfl) ?_
  obtain ⟨r,hr⟩ := hy.size
  obtain ⟨s,hs⟩ := slow
  refine ⟨r+s,fun i => ?_⟩
  rw [pow_add,← mul_assoc]
  exact Nat.mul_le_mul (hr i) (hs i)

set_option maxHeartbeats 800000 in
theorem splitRows (shift : A → ZMod p) (sa : Short n a) (fa : FastN n e a)
    (k : ∀ i, Y i → ℕ) (v : ∀ i, Y i → Vec p (c i)) (d : ∀ i, Y i → Vec p (a i))
    (hy : Listed n e t Y fy)
    (fk : FastN (n ∘ Sigma.fst) (withRow e fy) (fun z => k z.1 z.2))
    (pk : Poly (n ∘ Sigma.fst) (fun z : Σ i, Y i => k z.1 z.2))
    (fv : FastV (n ∘ Sigma.fst) (withRow e fy) (fun z => v z.1 z.2))
    (fd : FastV (n ∘ Sigma.fst) (withRow e fy) (fun z => d z.1 z.2)) :
    Keyed n e t (copies a A fy) (fun i y => splitKey (k i y.1) (d i y.1) y.2.1 (shift y.2.2)) ∧
    FastV (n ∘ Sigma.fst) (withRow e (copies a A fy)) (fun z => v z.1 z.2.1) ∧
    FastV (n ∘ Sigma.fst) (withRow e (copies a A fy)) (fun z => d z.1 z.2.1) := by
  let J := Σ i, Y i × Fin (a i) × A
  let u := (Sigma.fst : J → I)
  let env := withRow e (copies a A fy)
  let old : J → Σ i, Y i := fun z => ⟨z.1,z.2.1⟩
  let idx (z : J) := z.2.2.1
  have back : Fast (n ∘ u) env (withRow e fy ∘ old) :=
    Fast.pair (Can.fst ..) (Fast.fst (Can.snd ..))
  have fi : FastN (n ∘ u) env (fun z => (idx z).val) := Fast.fst (Fast.snd (Can.snd ..))
  have fs : FastF (n ∘ u) env (fun z => z.2.2.2) := Fast.snd (Fast.snd (Can.snd ..))
  have le (z : J) : (idx z).val ≤ a (u z) := (idx z).isLt.le
  have si := (sa.comp u).mono le
  have hd : FastV (n ∘ u) env (fun z => d z.1 z.2.1) := pullFast old back fd
  have pref := front_fast (sa.comp u) si fi le hd
  have digit := (hd.get idx fi (sa.poly.comp u)).zip fs (fun x y => x + shift y)
  refine ⟨⟨listedCopies A sa fa hy, ?_, ?_⟩, pullFast old back fv, hd⟩
  · exact Join.code_fast (pullFast old back fk) (Join.code_fast fi
      (Join.code_fast (Radix.code_fast si fi pref) digit))
  · exact Join.code_poly (pk.comp old) (Join.code_poly si.poly
      (Join.code_poly (Radix.code_poly si (fun z => front (idx z).val (d z.1 z.2.1)))
        (enc_poly (n ∘ u) (fun z => d z.1 z.2.1 (idx z) + shift z.2.2.2))))

end Boost.Shell.PassBuild
