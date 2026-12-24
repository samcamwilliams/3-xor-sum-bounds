/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.ExceptAccess

noncomputable section
open scoped Classical
namespace Boost.Offset
open Join Tensor

variable {I C A B Z : Type} [Fintype C] [Fintype A] [Fintype B] [Fintype Z]
  [AddCommGroup C] {n s m : I → ℕ} {e : I → Val}
  (mix : A → B → Z) (L : ∀ i, Sides C A (m i) (s i)) (R : ∀ i, Sides C B (m i) (s i))
  (δ : ∀ i, Fin (m i) → Wrd C (s i))

namespace Except

omit [AddCommGroup C] in
theorem RowsOK.change {e' : I → Val} (h : RowsOK n e L) (he : Fast n e' e) : RowsOK n e' L := by
  refine ⟨Fast.comp he h.fl,h.pl,?_⟩
  intro J p env u hd fu
  exact h.get p u (pullFast p hd he) fu

set_option maxHeartbeats 800000 in
theorem batch_can (hs : Short n s) (fs : FastN n e s) (pm : Poly n m)
    (hl : RowsOK n e L) (hr : RowsOK n e R) (hd : ListOK n e (fun i j => vec (δ i j))) :
    Can n e (fun i => duelWork (duels (L i) (R i)) + duelHits (duels (L i) (R i)) (δ i))
      (fun i => .arr (fun k => .num (store mix (L i) (R i) (δ i) k))) := by
  let a (i : I) := full (L i)
  let b (i : I) := full (R i)
  let p := (Sigma.fst : Idx a → I)
  let q := (Sigma.fst : Idx b → I)
  let r := (Sigma.fst : Idx (b ∘ p) → Idx a)
  have he : Fast (n ∘ p) (ext e a) (e ∘ p) := Can.fst _ _
  have he' : Fast (n ∘ q) (ext e b) (e ∘ q) := Can.fst _ _
  have he'' := Fast.extend he (b ∘ p)
  obtain ⟨fx,px⟩ := tag_fast true (δ := fun j => δ (p j)) (hs.comp p) (Fast.extend fs a)
    (pm.comp p) (ListOK.pull hd p he) (hl.get p (fun j => j.2) he FastN.idx)
  obtain ⟨fy,py⟩ := tag_fast false (δ := fun j => δ (q j)) (hs.comp q) (Fast.extend fs b)
    (pm.comp q) (ListOK.pull hd q he') (hr.get q (fun j => j.2) he' FastN.idx)
  have ha := hl.get (p ∘ r) (fun j => j.1.2) he'' (Fast.extend (FastN.idx (n := n) (e := e)) (b ∘ p))
  have hb := hr.get (p ∘ r) (fun j => j.2) he'' (FastN.idx (n := n ∘ p) (e := ext e a) (len := b ∘ p))
  obtain ⟨fk,pk⟩ := result_fast mix (hs.comp (p ∘ r)) (pullFast (p ∘ r) he'' fs)
    (pm.comp (p ∘ r)) ha hb
  have fw := ha.fw.mul hb.fw
  apply (join_ok (a := a) (b := b)
    (fun i u => tag true (δ i) (flat (L i) u)) (fun i v => tag false (δ i) (flat (R i) v))
    (fun i u v => resultKey mix (flat (L i) u) (flat (R i) v))
    (fun i u v => (flat (L i) u).wt * (flat (R i) v).wt)
    hl.fl hl.pl hr.fl hr.pl fx px fy py fk pk fw).le
  intro i
  dsimp only [a,b]
  rw [cost_eq, hit_eq]

end Except

theorem sideAnswers_ok (hs : Short n s) (fs : FastN n e s) (pm : Poly n m) (fm : FastN n e m)
    (hl : SidesOK n e L) (hr : SidesOK n e R) (hd : ListOK n e (fun i j => vec (δ i j))) :
    ∃ d, Can n e (fun i => m i * m i + duelWork (duels (L i) (R i)) +
      duelHits (duels (L i) (R i)) (δ i)) d ∧
      AnswersOK n d (fun i => sideAnswers mix (L i) (R i) (δ i)) := by
  obtain ⟨DL,hDL,hL⟩ := Except.rows_ok L fm pm hl
  obtain ⟨DR,hDR,hR⟩ := Except.rows_ok R fm pm hr
  let D (i : I) := Val.pair (e i) (.pair (DL i) (DR i))
  have he : Fast n D e := Can.fst _ _
  have h := Except.batch_can mix L R δ hs (Fast.comp he fs) pm
    (hL.change _ (Fast.fst (Can.snd _ _))) (hR.change _ (Fast.snd (Can.snd _ _)))
    (ListOK.pull hd id he)
  refine ⟨_,((keep (parallel hDL hDR)).comp (keep h)).le ?_,?_⟩
  · intro i; simp [add_assoc]
  intro J p env u z hf fu fz
  have fi := code_fast fu (Radix.code_fast (hs.comp p) (pullFast p (Fast.fst hf) (Fast.comp he fs)) fz)
  have pu : Poly (n ∘ p) (fun j => (u j).val) := (pm.comp p).mono fun j => (u j).isLt.le
  have pi := code_poly pu (Radix.code_poly (hs.comp p) z)
  apply (Fast.read (arr := fun j k => .num (Except.store mix (L (p j)) (R (p j)) (δ (p j)) k))
    (Fast.snd hf) fi pi).congr
  intro j; exact congrArg Val.num (Except.store_eq ..)

#print axioms sideAnswers_ok

end Boost.Offset
