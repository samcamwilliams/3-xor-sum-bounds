/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.ListFlatBase

noncomputable section
open scoped Classical
open Finset
namespace Boost.Joint
open Offset Offset.Join

variable {I : Type} {n a t : I → ℕ} {e A : I → Val}
  {X : I → Type} [∀ i, Fintype (X i)] {f : Bag X}

namespace ListFlat

theorem select (ha : Can n e t A) (fa : FastN n A a) (pa : Poly n a) (wa : Within n a t)
    (p : ∀ i, Fin (a i) → Prop) (hp : FastP (n ∘ Sigma.fst) (ext A a) (fun j => p j.1 j.2))
    (v : ∀ i, Fin (a i) → Val) (hv : Fast (n ∘ Sigma.fst) (ext A a) (fun j => v j.1 j.2))
    (s : ∀ i, {j // p i j} ≃ X i) (hs : ∀ i j, v i j.val = f i (s i j)) :
    Listed n e t X f := by
  let key (i : I) (j : Fin (a i)) : ℕ := if p i j then 1 else 0
  have fk : FastN (n ∘ Sigma.fst) (ext A a) (fun j => key j.1 j.2) :=
    hp.iteN (.const 1) (.const 0)
  have pk : Poly (n ∘ Sigma.fst) (fun j : Idx a => key j.1 j.2) := by
    apply (Poly.const 1).mono; intro j; unfold key; split <;> simp
  obtain ⟨D,hd,hg⟩ := group_ok key fa pa fk pk
  let B (i : I) := Val.pair (A i) (D i)
  have hA : Fast n B A := Can.fst _ _
  have hD : Fast n B D := Can.snd _ _
  let m (i : I) := groupSize (key i) 1
  let u (j : Idx m) := (groupIndex (key j.1) 1).symm j.2
  have fm : FastN n B m := hg.size id hD (.const 1) (.const 1)
  have fu : FastN (n ∘ Sigma.fst) (ext B m) (fun j => (u j).val.val) :=
    hg.lookup Sigma.fst (Fast.extend hD m) (.const 1) (.const 1) (fun j => j.2) FastN.idx
  let eqv (i : I) : {j // key i j = 1} ≃ {j // p i j} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun j => by simp [key])
  let r (i : I) := (groupIndex (key i) 1).symm.trans ((eqv i).trans (s i))
  have hm (i : I) : m i ≤ a i := groupSize_le ..
  refine pack r (pa.mono hm) (within_left wa hm) (chain ha ((attach hd).mono wa)) fm ?_
  refine (fetch Sigma.fst (fun j : Idx m => (u j).val) (v := v) hv (Fast.extend hA m) fu).congr ?_
  intro j
  exact hs j.1 (eqv j.1 (u j))

def firstImage {a : ℕ} {X Y : Type} (r : Fin a ≃ X) (g : X → Y) (key : Y → ℕ)
    (inj : Function.Injective key) :
    {j // groupRank (fun j => key (g (r j))) j = 0} ≃ {y // y ∈ Set.range g} := by
  let k (j : Fin a) := key (g (r j))
  refine Equiv.ofBijective (fun j => ⟨g (r j.val), r j.val, rfl⟩) ⟨?_,?_⟩
  · intro j l h
    have he : k j.val = k l.val := congrArg key (congrArg Subtype.val h)
    have hj : groupRank k j.val = 0 := j.property
    have hl : groupRank k l.val = 0 := l.property
    apply Subtype.ext
    rcases lt_trichotomy j.val l.val with hlt|heq|hgt
    · exact ((groupRank_strict k he hlt).ne (hj.trans hl.symm)).elim
    · exact heq
    · exact ((groupRank_strict k he.symm hgt).ne (hl.trans hj.symm)).elim
  · rintro ⟨_,x,rfl⟩
    obtain ⟨j,rfl⟩ := r.surjective x
    let z : Fin (groupSize k (k j)) := ⟨0, Nat.zero_lt_of_lt (groupRank_lt k j)⟩
    let l := (groupIndex k (k j)).symm z
    have hl : groupRank k l.val = 0 := congrArg Fin.val ((groupIndex k (k j)).apply_symm_apply z)
    exact ⟨⟨l.val,hl⟩, Subtype.ext (inj l.property)⟩

end ListFlat
open ListFlat

theorem Listed.filter (h : Listed n e t X f) (p : ∀ i, X i → Prop) [∀ i, DecidablePred (p i)]
    (hp : FastP (n ∘ Sigma.fst) (withRow e f) (fun j => p j.1 j.2)) :
    Listed n e t (fun i => {x // p i x}) (fun i x => f i x.val) := by
  obtain ⟨r,A,ha,fa,hr⟩ := rows h
  let z (j : Idx (sizeOfBag X)) : Σ i, X i := ⟨j.1,r j.1 j.2⟩
  refine select ha fa h.poly h.size (fun i j => p i (r i j))
    (Fast.comp hr (Fast.pull hp z)) (fun i j => f i (r i j)) (Fast.snd hr) ?_ ?_
  · exact fun i => (r i).subtypeEquivOfSubtype
  · intro i j; rfl

theorem Listed.image (h : Listed n e t X f) {Y : I → Type} {b : Bag Y}
    (g : ∀ i, X i → Y i) [∀ i, Fintype {y // y ∈ Set.range (g i)}]
    (key : ∀ i, Y i → ℕ) (inj : ∀ i, Function.Injective (key i))
    (fg : Fast (n ∘ Sigma.fst) (withRow e f) (fun j => b j.1 (g j.1 j.2)))
    (fk : FastN (n ∘ Sigma.fst) (withRow e f) (fun j => key j.1 (g j.1 j.2)))
    (pk : Poly (n ∘ Sigma.fst) (fun j : Σ i, X i => key j.1 (g j.1 j.2))) :
    Listed n e t (fun i => {y // y ∈ Set.range (g i)}) (fun i y => b i y.val) := by
  obtain ⟨r,A,ha,fa,hr⟩ := rows h
  let a := sizeOfBag X
  let z (j : Idx a) : Σ i, X i := ⟨j.1,r j.1 j.2⟩
  let k (i : I) (j : Fin (a i)) := key i (g i (r i j))
  obtain ⟨D,hd,hg⟩ := group_ok k fa h.poly (Fast.comp hr (Fast.pull fk z)) (pk.comp z)
  let B (i : I) := Val.pair (A i) (D i)
  have hA : Fast n B A := Can.fst _ _
  have hD : Fast n B D := Can.snd _ _
  have fr : FastN (n ∘ Sigma.fst) (ext B a) (fun j => groupRank (k j.1) j.2) :=
    hg.rank Sigma.fst (Fast.extend hD a) (fun j => j.2) FastN.idx
  have pr : Poly (n ∘ Sigma.fst) (fun j : Idx a => groupRank (k j.1) j.2) :=
    (h.poly.comp Sigma.fst).mono (fun j => (groupRank_lt ..).le.trans (groupSize_le ..))
  exact select (chain ha ((attach hd).mono h.size)) (Fast.comp hA fa) h.poly h.size
    (fun i j => groupRank (k i) j = 0) (fr.eq (.const 0) pr (.const 0))
    (fun i j => b i (g i (r i j))) (Fast.comp (idx_comp hA) (Fast.comp hr (Fast.pull fg z)))
    (fun i => firstImage (r i) (g i) (key i) (inj i)) (fun _ _ => rfl)

end Boost.Joint
