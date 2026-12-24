/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.CodeMass

noncomputable section
open scoped Classical
namespace Boost.Joint
open Boost.Offset
open Tensor

variable {I : Type} {n s m : I → ℕ} {e : I → Val} {L : ℕ}

namespace Code

theorem append_ok (M : ∀ i, Fin (m i) → Wrd (Mask L) (s i)) (v : ∀ i, Wrd (Mask L) (s i))
    (pm : Poly n m) (fm : FastN n e m) (hM : Fast n e (fun i => .tab fun r => vec (M i r)))
    (hv : FastV n e v) : Can n e (fun i => m i + 1)
      (fun i => .tab fun r => vec (append (M i) (v i) r)) := by
  let len (i : I) := m i + 1
  have pl : Poly n len := pm.add (.const 1)
  have fl : FastN n e len := fm.add (.const 1)
  apply (Can.tabBound (b := fun _ => 1) pl fl (fun i r => vec (append (M i) (v i) r))
    (fun _ => Nat.one_pos) (Fast.any ?_ _)).le (fun i => by simp [len])
  have test : FastP (n ∘ Sigma.fst) (ext e len) (fun z => z.2.val < m z.1) :=
    FastN.lt FastN.idx (Fast.extend fm len) pl.index (pm.comp Sigma.fst)
  apply Can.cond test
  · let A := {z : Idx len // z.2.val < m z.1}
    let p : A → I := fun z => z.val.1
    let r : ∀ z : A, Fin (m (p z)) := fun z => ⟨z.val.2.val, z.property⟩
    have old : Fast (n ∘ p) (fun z => ext e len z.val)
        (fun z => .tab fun j => vec (M (p z) j)) := pullFast p (Can.fst _ _) hM
    apply (Fast.get (f := fun z j => vec (M (p z) j)) old r (Can.snd _ _) (pm.comp p)).congr
    intro z
    change vec (M (p z) (r z)) = vec (append (M (p z)) (v (p z)) (r z).castSucc)
    rw [append, Fin.snoc_castSucc]
  · apply (Fast.pull (Fast.extend hv len) Subtype.val).congr
    intro z
    change vec (v z.val.1) = vec (append (M z.val.1) (v z.val.1) z.val.2)
    rw [Fin.eq_last_of_not_lt z.property, append, Fin.snoc_last]

variable (u : ℕ) (S : Finset (Mask L)) (hne : S.Nonempty)

theorem step_ok (M : ∀ i, Fin (m i) → Wrd (Mask L) (s i))
    (hs : Short n s) (fs : FastN n e s) (pm : Poly n m) (fm : FastN n e m)
    (hM : Fast n e (fun i => .tab fun r => vec (M i r))) :
    Can n e (fun i => m i + 1)
      (fun i => .tab fun r => vec (append (M i) (nextWord u S hne (M i)) r)) := by
  let v (i : I) := nextWord u S hne (M i)
  let env (i : I) := Val.pair (e i) (vec (v i))
  have hv : Can n e m env := Search.join (Fast.any Can.id _) (nextWord_ok u S hne M hs fs pm fm hM)
  have he : Fast n env e := Can.fst _ _
  exact (hv.comp (append_ok M v pm (Fast.comp he fm) (Fast.comp he hM) (Can.snd _ _))).mono
    (Within.add (.of_le fun _ => Nat.le_succ _) (.of_le fun _ => le_rfl))

theorem design_ok (hs : Short n s) (fs : FastN n e s) (pm : Poly n m) (fm : FastN n e m) :
    Can n e (fun i => m i ^ 2) (fun i => .tab fun r => vec (design u S hne (m i) (s i) r)) := by
  let state (i : I) (k : ℕ) := Val.tab fun r => vec (design u S hne k (s i) r)
  have init : Fast n e (fun i => state i 0) := by
    apply Fast.tab (FastN.const 0) (Slow.const 0) (fun i r => vec (design u S hne 0 (s i) r))
    exact (Can.const 0).congr fun z => Fin.elim0 z.2
  let env (z : Idx m) := Val.pair (ext e m z) (state z.1 z.2.val)
  let M (z : Idx m) := design u S hne z.2.val (s z.1)
  have he : Fast (n ∘ Sigma.fst) env (ext e m) := Can.fst _ _
  have body : Can (n ∘ Sigma.fst) env ((fun i => m i + 1) ∘ Sigma.fst)
      (fun z => state z.1 (z.2.val + 1)) := by
    have h := step_ok u S hne M (hs.comp Sigma.fst) (pullFast Sigma.fst (Fast.fst he) fs)
      pm.index (Fast.snd he) (Can.snd _ _)
    exact h.le fun z => Nat.succ_le_succ z.2.isLt.le
  have loop := Can.iterBound (b := fun i => m i + 1) pm fm state init (fun _ => Nat.succ_pos _) body
  apply loop.mono
  simp only [mul_add, mul_one]
  exact Within.add (f := fun i => m i * m i) (g := m) (.of_le fun _ => by rw [sq])
    (.of_le fun i => Nat.le_self_pow (by decide : 2 ≠ 0) _)

end Code

theorem code_ok (u : ℕ) (S : Finset (Mask L)) (hne : S.Nonempty)
    (hs : Short n s) (fs : FastN n e s) (pm : Poly n m) (fm : FastN n e m) :
    ∃ d, Can n e (fun i => m i ^ 4) d ∧
      ListOK n d (fun i r => vec (design u S hne (m i) (s i) r)) := by
  refine ⟨_, (Code.design_ok u S hne hs fs pm fm).le (fun i => ?_), ?_⟩
  · by_cases h : m i = 0
    · simp [h]
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by decide)
  · intro J p env r hd hr
    exact Fast.get (f := fun j t => vec (design u S hne (m (p j)) (s (p j)) t))
      hd r hr (pm.comp p)

#print axioms code_ok
#print axioms design_load
#print axioms design_mem

end Boost.Joint
