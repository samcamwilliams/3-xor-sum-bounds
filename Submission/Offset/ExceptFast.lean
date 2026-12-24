/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.ExceptLists

noncomputable section
open scoped Classical
namespace Boost.Offset.Except
open Tensor

variable {I A B G C K H E : Type} {n s m : I → ℕ} {e : I → Val}
  [Fintype A] [Fintype B] [Fintype G] [Fintype C]

theorem build_ok (sets : ∀ i, Wrd (Finset A) (s i))
    (k : ∀ i, Wrd A (s i) → Wrd B (s i) → Wrd G (s i))
    (c : ∀ i, Wrd A (s i) → Wrd B (s i) → Wrd C (s i))
    (wt : ∀ i, Wrd A (s i) → Wrd B (s i) → ℤ)
    (hs : Short n s) (fs : FastN n e s) (fsets : FastV n e sets)
    (body : ∀ {J : Type} (p : J → I) {d : J → Val}
      (x : ∀ j, Wrd A (s (p j))) (y : ∀ j, Wrd B (s (p j))),
      Fast (n ∘ p) d (e ∘ p) → FastV (n ∘ p) d x → FastV (n ∘ p) d y →
      FastV (n ∘ p) d (fun j => k (p j) (x j) (y j)) ∧
      FastV (n ∘ p) d (fun j => c (p j) (x j) (y j)) ∧
      FastZ (n ∘ p) d (fun j => wt (p j) (x j) (y j))) :
    SideOK n e (fun i => build (sets i) (k i) (c i) (wt i)) := by
  let len (i : I) := width (sets i) B
  let p := (Sigma.fst : Idx len → I)
  let r (j : Idx len) := tickets (sets j.1) B j.2
  have fl := Radix.length_fast hs fs fsets
  have pl := Radix.length_poly hs sets
  have fb := (FastN.const (Fintype.card B)).pow fs hs.slow
  have pb := hs.pow (Fintype.card B)
  have pt : Poly n len := pl.mul pb
  let xy (j : Idx len) : Fin (∏ t, (sets j.1 t).card) × Fin (Fintype.card B ^ s j.1) :=
    finProdFinEquiv.symm j.2
  have fx : FastV (n ∘ p) (ext e len) (fun j => (r j).1.val) := by
    exact Radix.enum_fast (hs.comp p) (Fast.extend fs len)
      (a := fun j => sets (p j)) (Fast.extend fsets len)
      (k := fun j => (xy j).1) (FastN.div FastN.idx (Fast.extend fb len) pt.index (pb.comp p))
  have fy : FastV (n ∘ p) (ext e len) (fun j => (r j).2) := by
    exact Radix.all_fast (A := B) (hs.comp p) (Fast.extend fs len)
      (k := fun j => (xy j).2) (FastN.mod FastN.idx (Fast.extend fb len) pt.index (pb.comp p))
  obtain ⟨fk,fc,fw⟩ := body p _ _ (Can.fst _ _) fx fy
  exact ⟨fl.mul fb,pt,Radix.code_fast (hs.comp p) (Fast.extend fs len) fk,
    Radix.code_poly (hs.comp p) _,fc,fx,fw⟩

variable {L : ℕ} [Fintype K] [Fintype H] [Fintype E]
  [AddCommGroup K] [AddCommGroup H] [AddCommGroup C]
  (cap : ℕ) (w : Fin L → K × H) (P : ∀ i, Plan (K × H) L (m i) (s i))
  (D : ∀ i, Job (K × H) E C (s i)) (a b : ∀ i, Wrd (K × H) (s i))

omit [AddCommGroup K] [AddCommGroup H] in
theorem section_fast (hs : Short n s) (fs : FastN n e s) (hp : PlanOK n e P)
    (i j : ∀ z, Fin (m z)) (fi : FastN n e (fun z => (i z).val))
    (fj : FastN n e (fun z => (j z).val)) :
    FastV n e (fun z => sectionMask cap (P z) (i z) (j z)) := by
  have f : FastV n e (fun z => (P z).masks (i z)) := hp.masks id i Can.id fi
  have g : FastV n e (fun z => (P z).masks (j z)) := hp.masks id j Can.id fj
  exact FastV.zip hs fs f g (slice cap)

theorem left_fast (hs : Short n s) (fs : FastN n e s) (fa : FastV n e a)
    {v : ∀ i, Wrd (K × Cube L) (s i)} (fv : FastV n e v) :
    FastV n e (fun i => leftAt w (a i) (v i)) :=
  FastV.sub hs fs fa (FastV.map hs fs fv (chart w))

theorem right_fast (hs : Short n s) (fs : FastN n e s) (hp : PlanOK n e P) (fb : FastV n e b)
    (i : ∀ z, Fin (m z)) (fi : FastN n e (fun z => (i z).val))
    {v : ∀ z, Wrd (K × Cube L) (s z)} (fv : FastV n e v) :
    FastV n e (fun z => rightAt w (P z) (b z) (i z) (v z)) := by
  have f : FastV n e (fun z => (P z).masks (i z)) := hp.masks id i Can.id fi
  have g : FastV n e (fun z => (P z).offsets (i z)) := hp.offsets id i Can.id fi
  exact FastV.add hs fs (FastV.add hs fs fb g) (FastV.zip hs fs f fv (wing w))

omit [AddCommGroup C] in
theorem lSide_ok (hs : Short n s) (fs : FastN n e s) (hp : PlanOK n e P) (hd : JobOK n e D)
    (fa : FastV n e a) : SidesOK n e (fun z => lSide cap w (P z) (D z) (a z)) := by
  intro J p env i j he fi fj
  have fp := pullFast p he fs
  have fm := section_fast cap (fun z => P (p z)) (hs.comp p) fp (hp.pull p he) i j fi fj
  unfold lSide
  refine build_ok _ _ _ _ (hs.comp p) fp (FastV.map (hs.comp p) fp fm cubes) ?_
  intro R q d x y hf fx fy
  let r := p ∘ q
  have h := pullFast q hf he
  have fr := pullFast r h fs
  have f1 := FastV.map (hs.comp r) fr fy Prod.fst
  have f2 := FastV.map (hs.comp r) fr fy Prod.snd
  have fq := FastV.map (hs.comp r) fr fx (bits w)
  have farg : FastV (n ∘ r) d (fun z => xArg w (a (r z)) (x z) (y z)) :=
    FastV.sub (hs.comp r) fr (FastV.sub (hs.comp r) fr (pullFast r h fa) f1) fq
  exact ⟨fy,hd.f r _ _ h farg f2,hd.wf r _ _ h farg f2⟩

theorem rSide_ok (hs : Short n s) (fs : FastN n e s) (hp : PlanOK n e P) (hd : JobOK n e D)
    (fa : FastV n e a) (fb : FastV n e b) :
    SidesOK n e (fun z => rSide cap w (P z) (D z) (a z) (b z)) := by
  intro J p env i j he fi fj
  have fp := pullFast p he fs
  have fm := section_fast cap (fun z => P (p z)) (hs.comp p) fp (hp.pull p he) i j fi fj
  unfold rSide
  refine build_ok _ _ _ _ (hs.comp p) fp
    (FastV.map (hs.comp p) fp fm (fun u => (Finset.univ : Finset K) ×ˢ cubes uᶜ)) ?_
  intro R q d v u hf fv fu
  let r := p ∘ q
  have h := pullFast q hf he
  have fr := pullFast r h fs
  have hsr := hs.comp r
  have fx := left_fast w (fun z => a (r z)) hsr fr (pullFast r h fa) fv
  have gy := right_fast w (fun z => P (r z)) (fun z => b (r z)) hsr fr (hp.pull r h)
    (pullFast r h fb) (fun z => i (q z)) (pullFast q hf fi) fv
  have fy := right_fast w (fun z => P (r z)) (fun z => b (r z)) hsr fr (hp.pull r h)
    (pullFast r h fb) (fun z => j (q z)) (pullFast q hf fj) fv
  have ft := hd.tag r _ h (FastV.add hsr fr fx gy)
  have fg : FastV (n ∘ r) d (fun z => (D (r z)).g (rightAt w (P (r z)) (b (r z))
      (j (q z)) (v z)) (u z)) := hd.g r _ _ h fy fu
  exact ⟨FastV.zip hsr fr fv fu (fun x t => (chart w x,t)),FastV.sub hsr fr ft fg,
    hd.wg r _ _ h fy fu⟩

end Boost.Offset.Except
