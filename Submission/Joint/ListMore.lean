/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.ListCore
import Submission.Joint.ListFlat
import Submission.Joint.ListJoin

noncomputable section
open scoped Classical
open Finset
namespace Boost.Joint

variable {I A : Type} [Fintype A] {n s t v : I → ℕ} {e : I → Val}
  {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] {f : Bag X} {g : Bag Y}

theorem Listed.mono (h : Listed n e t X f) (ht : Within n t v) : Listed n e v X f := by
  obtain ⟨r,hr⟩ := h.build
  obtain ⟨a,ha⟩ := h.size
  obtain ⟨b,hb⟩ := ht
  refine ⟨h.poly,⟨a+b+1,fun i => (ha i).trans ?_⟩,r,hr.mono ⟨b,hb⟩⟩
  rw [pow_add, pow_add, pow_one]
  have ho : 0 < (v i + 1) * ((n i).log2 + 2)^b := by positivity
  calc
    (t i+1)*((n i).log2+2)^a ≤ (2*((v i+1)*((n i).log2+2)^b))*((n i).log2+2)^a := by gcongr; have := hb i; omega
    _ ≤ (((n i).log2+2)*((v i+1)*((n i).log2+2)^b))*((n i).log2+2)^a := by gcongr; omega
    _ = _ := by ring

theorem Listed.fin (ps : Poly n s) (fs : FastN n e s) :
    Listed n e s (fun i => Fin (s i)) (fun _ a => .nat a.val) :=
  ListFlat.pack (fun _ => Equiv.refl _) ps (Within.of_le fun _ => le_rfl)
    (Fast.any .id _) fs FastN.idx

theorem Listed.words (A : Type) [Fintype A] (ss : Short n s) (fs : FastN n e s) :
    Listed n e (fun i => Fintype.card A ^ s i) (fun i => Fin (s i) → A) (fun _ a => vec a) :=
  ListFlat.pack (fun i => Radix.all (A := A) (s i)) (ss.pow (Fintype.card A)) (Within.of_le fun _ => le_rfl)
    (Fast.any .id _) ((FastN.const (Fintype.card A)).pow fs ss.slow)
    (Radix.all_fast (A := A) (ss.comp Sigma.fst) (Fast.extend fs _)
      (k := fun j : Idx (fun i => Fintype.card A ^ s i) => j.2) FastN.idx)

theorem Listed.enum [DecidableEq A] (ss : Short n s) (fs : FastN n e s) (a : ∀ i, Fin (s i) → Finset A)
    (fa : FastV n e a) : Listed n e (fun i => ∏ j, (a i j).card)
      (fun i => {x : Fin (s i) → A // ∀ j, x j ∈ a i j}) (fun _ x => vec x.val) :=
  ListFlat.pack (fun i => Radix.enum (a i)) (Radix.length_poly ss a)
    (Within.of_le fun _ => le_rfl) (Fast.any .id _) (Radix.length_fast ss fs fa)
    (Radix.enum_fast (a := fun j : Idx (fun i => ∏ j, (a i j).card) => a j.1) (ss.comp Sigma.fst) (Fast.extend fs _)
      (Fast.extend fa _) (k := fun j => j.2) FastN.idx)

theorem Listed.thenRun {r : I → Val} (hr : Can n e v r) (h : Listed n r v X f) :
    Listed n e v X f := by
  obtain ⟨a,ha⟩ := h.build
  exact ⟨h.poly,h.size,a,Tensor.serial hr ha⟩

theorem Listed.prod (h : Listed n e t X f) (hy : Listed n e v Y g) :
    Listed n e (fun i => t i + sizeOfBag X i * v i) (fun i => X i × Y i)
      (fun i z => .pair (f i z.1) (g i z.2)) := by
  have inner := hy.pull (Sigma.fst : (Σ i, X i) → I) (d := withRow e f) (Can.fst ..)
  apply Listed.le ((h.bind inner).map (Y := fun i => X i × Y i) (fun i => Equiv.sigmaEquivProd (X i) (Y i))
    (g := fun i z => .pair (f i z.1) (g i z.2)) (Can.snd ..))
  intro i; simp [sizeOfBag]

end Boost.Joint
