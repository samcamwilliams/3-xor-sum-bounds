/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.JoinRoster

noncomputable section
open scoped Classical
namespace Boost.Offset
open Join

variable {I : Type} {n a l : I → ℕ} {e : I → Val}

theorem Join.before_fast {d : ∀ i, Fin (a i) → ℕ} {q : I → ℕ}
    (ht : Fast n e (fun i => tree (fun _ => 0) Fin.val (d i) (l i)))
    (fl : FastN n e l) (sl : Short n l) (fq : FastN n e q) (hq : ∀ i, q i < 2 ^ l i) :
    FastN n e (fun i => before (d i) (q i)) := by
  apply (tree_get (a := a) (x := fun _ _ => 0) (t := fun _ => Fin.val) (w := d)
    ht fl sl (.const 0) (.const 0) fq hq).congr
  intro i; simp [pref, before]

theorem Join.owner_fast {d : ∀ i, Fin (a i) → ℕ} {q : I → ℕ}
    (ht : Fast n e (fun i => tree (fun _ => 0) (ends (d i)) (fun _ => 1) (l i)))
    (fl : FastN n e l) (sl : Short n l) (fq : FastN n e q) (hq : ∀ i, q i + 1 < 2 ^ l i) :
    FastN n e (fun i => owner (d i) (q i)) := by
  apply (tree_get (a := a) (x := fun _ _ => 0) (t := fun i => ends (d i)) (w := fun _ _ => 1)
    ht fl sl (.const 0) (.const 0) (fq.add (.const 1)) hq).congr
  intro i; simp [pref, owner]

theorem flatten_ok (d : ∀ i, Fin (a i) → ℕ) (fa : FastN n e a) (pa : Poly n a)
    (fd : FastN (n ∘ Sigma.fst) (ext e a) (fun j => d j.1 j.2))
    (pd : Poly (n ∘ Sigma.fst) (fun j : Idx a => d j.1 j.2)) :
    ∃ D : I → Val, Can n e a D ∧ FlatOK n D d := by
  let m (i : I) := ∑ u, d i u
  have pm : Poly n m := flat_poly d pa pd
  obtain ⟨c,hc⟩ := pa.add pm
  let l (i : I) := Digits.cap (n i) c
  have hl (i : I) : a i + m i < 2 ^ l i := Digits.lt_cap_pow (hc i)
  have sl : Short n l := Digits.cap_short n c
  have fl : FastN n e l := Digits.cap_fast c
  let T (i : I) := tree (fun _ => 0) Fin.val (d i) (l i)
  have ht : Can n e a T := tree_can (fun _ _ => 0) (fun _ => Fin.val) d fa pa fl sl
    (.const 0) (.const 0) FastN.idx pa.index fd
  let A (i : I) := Val.pair (e i) (T i)
  have he : Fast n A e := Can.fst _ _
  have hT : Fast n A T := Can.snd _ _
  have fl' : FastN n A l := Fast.comp he fl
  have fa' : FastN n A a := Fast.comp he fa
  have fe : FastN (n ∘ Sigma.fst) (ext A a) (fun j => ends (d j.1) j.2) := by
    refine before_fast (a := a ∘ Sigma.fst) (d := fun j => d j.1) (l := l ∘ Sigma.fst)
      (Fast.extend hT a) (Fast.extend fl' a) (sl.comp Sigma.fst) (FastN.idx.add (.const 1)) ?_
    intro j; exact Nat.lt_of_le_of_lt j.2.isLt ((Nat.le_add_right ..).trans_lt (hl j.1))
  have pe : Poly (n ∘ Sigma.fst) (fun j : Idx a => ends (d j.1) j.2) :=
    (pm.comp Sigma.fst).mono fun _ => before_le ..
  let U (i : I) := tree (fun _ => 0) (ends (d i)) (fun _ => 1) (l i)
  have hu : Can n A a U := tree_can (fun _ _ => 0) (fun i => ends (d i)) (fun _ _ => 1)
    fa' pa fl' sl (.const 0) (.const 0) fe pe (.const 1)
  let D (i : I) := Val.pair (A i) (U i)
  have hD : Fast n D A := Can.fst _ _
  have hf {J : Type} {env : J → Val} (p : J → I) (hd : Fast (n ∘ p) env (D ∘ p))
      (r : ∀ j, Fin (m (p j))) (fr : FastN (n ∘ p) env (fun j => (r j).val)) :
      FastN (n ∘ p) env (fun j => ((roster (d (p j))).symm (r j)).1.val) := by
    simp_rw [roster_first]
    refine owner_fast (a := a ∘ p) (d := fun j => d (p j)) (l := l ∘ p) (Fast.snd hd)
      (Fast.comp (Fast.fst hd) (Fast.pull fl' p)) (sl.comp p) fr ?_
    intro j
    exact Nat.lt_of_le_of_lt (r j).isLt ((Nat.le_add_left ..).trans_lt (hl (p j)))
  refine ⟨D,chain (attach ht) (attach hu),?_,hf,?_⟩
  · have hm := before_fast (a := a) (d := d) (l := l) hT fl' sl fa'
      (fun i => (Nat.le_add_right ..).trans_lt (hl i))
    simpa only [before_end] using Fast.comp hD hm
  · intro J env p hd r fr
    let u := fun j => ((roster (d (p j))).symm (r j)).1
    have fb := before_fast (a := a ∘ p) (d := fun j => d (p j)) (l := l ∘ p)
      (Fast.snd (Fast.fst hd)) (Fast.comp (Fast.fst hd) (Fast.pull fl' p)) (sl.comp p)
      (hf p hd r fr) (fun j => (u j).isLt.trans ((Nat.le_add_right ..).trans_lt (hl (p j))))
    have pr : Poly (n ∘ p) (fun j => (r j).val) := (pm.comp p).mono fun j => (r j).isLt.le
    simp_rw [roster_second]
    exact fr.sub fb pr ((pm.comp p).mono fun _ => before_le ..)

#print axioms flatten_ok

end Boost.Offset
