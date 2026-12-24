/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.Oracle
import Submission.Offset.PaBasic
import Submission.Boost.Hash

noncomputable section
open scoped Classical
open Finset
namespace Boost.Offset.Bridge

section
variable {n : ℕ} {A : Type} (S : Finset (Fin n)) (K : Fin n → ℕ)

def found (z : ℕ) := ∃ a ∈ S, K a = z

def fetch (F : Fin n → A) (v : A) (z : ℕ) : A :=
  if h : found S K z then F h.choose else v

theorem fetch_hit (F : Fin n → A) (v : A) {z : ℕ} (hu : Set.InjOn K ↑S)
    {a : Fin n} (ha : a ∈ S) (he : K a = z) : fetch S K F v z = F a := by
  have h : found S K z := ⟨a,ha,he⟩
  rw [fetch,dif_pos h]
  exact congrArg F (hu h.choose_spec.1 ha (h.choose_spec.2.trans he.symm))

theorem fetch_miss (F : Fin n → A) (v : A) {z : ℕ} (hn : ¬found S K z) :
    fetch S K F v z = v := dif_neg hn

def pos (z : ℕ) := fetch S K (fun a => a.val + 1) 0 z

theorem pos_bound (z : ℕ) : pos S K z ≤ n := by
  unfold pos fetch
  split
  · exact Fin.isLt _
  · exact Nat.zero_le _

theorem pos_iff (z : ℕ) : 0 < pos S K z ↔ found S K z := by
  unfold pos fetch
  split <;> simp_all

def dict := Val.arr fun z => .nat (pos S K z)

theorem dict_eq (hu : Set.InjOn K ↑S) :
    dict S K = Val.hist K (fun a => if a ∈ S then (a.val+1 : ℕ) else 0) := by
  unfold dict Val.hist
  congr 1
  funext z
  by_cases h : found S K z
  · obtain ⟨a,ha,he⟩ := h
    rw [sum_eq_single a]
    · simp [pos,fetch_hit S K _ _ hu ha he,he,ha,Val.nat]
    · intro b _ hne
      by_cases hb : b ∈ S
      · have hh : K b ≠ z := fun e => hne (hu hb ha (e.trans he.symm))
        simp [hh]
      · simp [hb]
    · simp
  · rw [sum_eq_zero]
    · simp [pos,fetch_miss S K _ _ h,Val.nat]
    · intro a _
      by_cases ha : a ∈ S
      · have hh : K a ≠ z := fun e => h ⟨a,ha,e⟩
        simp [hh]
      · simp [ha]
end

variable {I J : Type} {n : I → ℕ} {e : I → Val}
  {S : ∀ i, Finset (Fin (n i))} {K : ∀ i, Fin (n i) → ℕ}

theorem dict_can (hm : FastP (n ∘ Sigma.fst) (ext e n) (fun a => a.2 ∈ S a.1))
    (fk : FastN (n ∘ Sigma.fst) (ext e n) (fun a => K a.1 a.2))
    (pk : Poly (n ∘ Sigma.fst) (fun a : Idx n => K a.1 a.2)) (hu : ∀ i, Set.InjOn (K i) ↑(S i)) :
    Can n e n (fun i => dict (S i) (K i)) := by
  apply (Can.histFast (Poly.self n) Can.size K
    (fun i a => if a ∈ S i then (a.val+1 : ℕ) else 0) pk
    (Fast.pair fk (hm.iteZ (FastN.idx.add (.const 1)).cast (.const 0)))).congr
  exact fun i => (dict_eq _ _ (hu i)).symm

theorem fetch_fast {A : I → Type} (wrap : ∀ i, A i → Val) (F : ∀ i, Fin (n i) → A i)
    (v : ∀ i, A i) (hf : Fast (n ∘ Sigma.fst) (ext e n) (fun a => wrap a.1 (F a.1 a.2)))
    (hv : Fast n e (fun i => wrap i (v i))) (u : J → I) {d : J → Val} (z : J → ℕ)
    (he : Fast (n ∘ u) d (e ∘ u)) (hd : Fast (n ∘ u) d (fun j => dict (S (u j)) (K (u j))))
    (fz : FastN (n ∘ u) d z) (pz : Poly (n ∘ u) z) :
    Fast (n ∘ u) d (fun j => wrap (u j) (fetch (S (u j)) (K (u j)) (F (u j)) (v (u j)) (z j))) := by
  let hit := fun j => found (S (u j)) (K (u j)) (z j)
  let idx := fun j => pos (S (u j)) (K (u j)) (z j)
  have fp : FastN (n ∘ u) d idx := Fast.read
    (arr := fun j k => .nat (pos (S (u j)) (K (u j)) k)) hd fz pz
  have pp : Poly (n ∘ u) idx := (Poly.self _).mono fun _ => pos_bound ..
  have fh : FastP (n ∘ u) d hit := by
    apply ((FastN.const 0).lt fp (.const 0) pp).congr
    intro j
    simp only [idx,hit,pos_iff]
  apply Can.cond fh
  · let q := fun j : {j // hit j} => j.val
    let a : ∀ j : {j // hit j}, Fin (n (u (q j))) := fun j => j.property.choose
    have fa : FastN (n ∘ u ∘ q) (d ∘ q) (fun j => (a j).val) := by
      apply (Fast.pull (fp.sub (.const 1) pp (.const 1)) q).congr
      intro j
      have hj : found (S (u (q j))) (K (u (q j))) (z (q j)) := j.property
      change Val.nat (idx (q j) - 1) = _
      rw [show idx (q j) = (a j).val + 1 from dif_pos hj,Nat.add_sub_cancel]
    apply (Fast.comp (Fast.pair (Fast.pull he q) fa)
      (Fast.pull hf (fun j => ⟨u (q j),a j⟩))).congr
    intro j
    rw [fetch,dif_pos j.property]
    rfl
  · apply (Fast.pull (Tensor.pullFast u he hv) Subtype.val).congr
    intro j
    rw [fetch,dif_neg j.property]
    rfl

end Boost.Offset.Bridge
