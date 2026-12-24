/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.ExceptRows

noncomputable section
open scoped Classical
namespace Boost.Offset.Except
open Join Tensor

variable {I J C A B Z : Type} {n s m : I → ℕ} {e : I → Val} [Fintype C] [Fintype A]

structure RowOK (n : I → ℕ) (e : I → Val) {s m : I → ℕ} (r : ∀ i, Row C A (m i) (s i)) : Prop where
  fi : FastN n e (fun i => (r i).i.val)
  fj : FastN n e (fun i => (r i).j.val)
  fk : FastN n e (fun i => (r i).key)
  pk : Poly n (fun i => (r i).key)
  fc : FastV n e (fun i => (r i).color)
  fd : FastV n e (fun i => (r i).data)
  fw : FastZ n e (fun i => (r i).wt)

structure RowsOK (n : I → ℕ) (e : I → Val) {s m : I → ℕ} (T : ∀ i, Sides C A (m i) (s i)) : Prop where
  fl : FastN n e (fun i => full (T i))
  pl : Poly n (fun i => full (T i))
  get {J : Type} (p : J → I) {d : J → Val} (u : ∀ j, Fin (full (T (p j))))
    (he : Fast (n ∘ p) d (e ∘ p)) (fu : FastN (n ∘ p) d (fun j => (u j).val)) :
    RowOK (n ∘ p) d (fun j => flat (T (p j)) (u j))

theorem ij_fast (fm : FastN n e m) (pm : Poly n m) (t : ∀ i, Fin (m i * m i))
    (ft : FastN n e (fun i => (t i).val)) :
    FastN n e (fun i => (ij (t i)).1.val) ∧ FastN n e (fun i => (ij (t i)).2.val) := by
  have pt : Poly n (fun i => (t i).val) := (pm.mul pm).mono (fun i => (t i).isLt.le)
  exact ⟨ft.div fm pt pm, ft.mod fm pt pm⟩

theorem rows_ok (T : ∀ i, Sides C A (m i) (s i)) (fm : FastN n e m) (pm : Poly n m)
    (ht : SidesOK n e T) : ∃ D, Can n e (fun i => m i * m i) D ∧ RowsOK n D T := by
  let mm (i : I) := m i * m i
  let p := (Sigma.fst : Idx mm → I)
  let i (z : Idx mm) := (ij z.2).1
  let j (z : Idx mm) := (ij z.2).2
  obtain ⟨fi,fj⟩ := ij_fast (m := m ∘ p) (Fast.extend fm mm) (pm.comp p) (fun z => z.2) FastN.idx
  have h := ht p i j (Can.fst _ _) fi fj
  have eq := fi.eq fj ((pm.comp p).mono fun z => (i z).isLt.le)
    ((pm.comp p).mono fun z => (j z).isLt.le)
  have fd : FastN (n ∘ p) (ext e mm) (fun z => sizes (T z.1) z.2) := by
    apply (eq.iteN (.const 0) h.fl).congr
    intro z
    simp only [sizes,cut,Fin.val_inj,i,j,p]
  have pd : Poly (n ∘ p) (fun z => sizes (T z.1) z.2) := by
    refine h.pl.mono fun z => ?_
    unfold sizes cut; split
    · exact Nat.zero_le _
    · exact le_rfl
  obtain ⟨F,hF,hg⟩ := flatten_ok (fun i => sizes (T i)) (fm.mul fm) (pm.mul pm) fd pd
  refine ⟨_,keep hF,Fast.comp (Can.snd _ _) hg.size,flat_poly _ (pm.mul pm) pd,?_⟩
  intro J q env u he fu
  let r (z : J) := (roster (sizes (T (q z)))).symm (u z)
  have f1 := hg.first q (Fast.snd he) u fu
  have f2 := hg.second q (Fast.snd he) u fu
  obtain ⟨fi',fj'⟩ := ij_fast (m := m ∘ q) (pullFast q (Fast.fst he) fm) (pm.comp q)
    (fun z => (r z).1) f1
  have h' := ht q (fun z => (ij (r z).1).1) (fun z => (ij (r z).1).2) (Fast.fst he) fi' fj'
  obtain ⟨fk,pk,fc,ft,fw⟩ := h'.eval (fun z => liftIdx _ _ (r z).2) f2
  exact ⟨fi',fj',fk,pk,fc,ft,fw⟩

theorem tag_fast [AddCommGroup C] (side : Bool) {δ : ∀ i, Fin (m i) → Wrd C (s i)}
    (hs : Short n s) (fs : FastN n e s) (pm : Poly n m)
    (hd : ListOK n e (fun i r => vec (δ i r)))
    {r : ∀ i, Row C A (m i) (s i)} (h : RowOK n e r) :
    FastN n e (fun i => tag side (δ i) (r i)) ∧ Poly n (fun i => tag side (δ i) (r i)) := by
  let v (i : I) := if side then (r i).i else (r i).j
  have fv : FastN n e (fun i => (v i).val) := by
    cases side
    · exact h.fj
    · exact h.fi
  have fc : FastV n e (fun i => δ i (v i)) := hd id v Can.id fv
  have fx := FastV.sub hs fs h.fc fc
  have pi : Poly n (fun i => (r i).i.val) := pm.mono fun i => (r i).i.isLt.le
  have pj : Poly n (fun i => (r i).j.val) := pm.mono fun i => (r i).j.isLt.le
  exact ⟨code_fast (code_fast h.fi h.fj) (code_fast h.fk (Radix.code_fast hs fs fx)),
    code_poly (code_poly pi pj) (code_poly h.pk (Radix.code_poly hs _))⟩

theorem result_fast [Fintype B] [Fintype Z] (mix : A → B → Z)
    (hs : Short n s) (fs : FastN n e s) (pm : Poly n m)
    {a : ∀ i, Row C A (m i) (s i)} {b : ∀ i, Row C B (m i) (s i)}
    (ha : RowOK n e a) (hb : RowOK n e b) :
    FastN n e (fun i => resultKey mix (a i) (b i)) ∧ Poly n (fun i => resultKey mix (a i) (b i)) := by
  have fi := ha.fi
  have pi : Poly n (fun i => (a i).i.val) := pm.mono fun i => (a i).i.isLt.le
  have fv := FastV.zip hs fs ha.fd hb.fd mix
  exact ⟨code_fast fi (Radix.code_fast hs fs fv),code_poly pi (Radix.code_poly hs _)⟩

end Boost.Offset.Except
