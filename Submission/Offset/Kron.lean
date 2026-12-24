/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.KronDefs
import Submission.Boost.TensorEval

noncomputable section
open scoped Classical
namespace Boost.Offset
open Tensor

variable {I A B : Type} [Fintype A] [Fintype B] {n s : I → ℕ} {e : I → Val}

theorem tabZ_get {f : ∀ i, (Fin (s i) → A) → ℤ} {x : ∀ i, Fin (s i) → A}
    (hs : Short n s) (fs : FastN n e s) (hf : Fast n e (fun i => tabZ (f i)))
    (hx : FastV n e x) : FastZ n e (fun i => f i (x i)) := by
  apply (Fast.get (f := fun i j => .num (f i (Radix.all (s i) j))) hf
    (fun i => (Radix.all (s i)).symm (x i)) (Radix.rank_fast hs fs hx)
    (hs.pow (Fintype.card A))).congr
  intro i
  rw [Equiv.apply_symm_apply]

theorem tabZ_ok (f : ∀ i, (Fin (s i) → A) → ℤ) (hs : Short n s) (fs : FastN n e s)
    (body : ∀ {J : Type} (p : J → I) {d : J → Val} (x : ∀ j, Fin (s (p j)) → A),
      Fast (n ∘ p) d (e ∘ p) → FastV (n ∘ p) d x → FastZ (n ∘ p) d (fun j => f (p j) (x j))) :
    Can n e (fun i => Fintype.card A ^ s i) (fun i => tabZ (f i)) := by
  let len (i : I) := Fintype.card A ^ s i
  have fx : FastV (n ∘ Sigma.fst) (ext e len) (fun j => Radix.all (s j.1) j.2) :=
    Radix.all_fast (hs.comp Sigma.fst) (Fast.extend fs len) (A := A) (k := fun j => j.2) FastN.idx
  have val := body Sigma.fst _ (Can.fst _ _) fx
  exact (Can.tabBound (b := fun _ => 1) (hs.pow (Fintype.card A))
    (FastN.pow (.const _) fs hs.slow) (fun i j => .num (f i (Radix.all (s i) j)))
    (fun _ => Nat.one_pos) (Fast.any val _)).le fun _ => by simp

private theorem tabZ_map (m : B → A) (f : ∀ i, (Fin (s i) → A) → ℤ)
    (hs : Short n s) (fs : FastN n e s) (hf : Fast n e (fun i => tabZ (f i))) :
    Can n e (fun i => Fintype.card B ^ s i) (fun i => tabZ (fun x => f i (m ∘ x))) := by
  apply tabZ_ok _ hs fs
  intro J p d x he hx
  refine tabZ_get (f := fun j => f (p j)) (x := fun j => m ∘ x j) (hs.comp p)
    (pullFast p he fs) (pullFast p he hf) ?_
  apply FastV.tab (pullFast p he fs) (hs.slow.comp p)
  have hv : FastV ((n ∘ p) ∘ Sigma.fst) (ext d (s ∘ p)) (fun t => x t.1) := Fast.extend hx _
  exact (hv.get (fun t => t.2) FastN.idx ((hs.poly.comp p).comp Sigma.fst)).map m

private theorem square_step (W : A → A → ℤ) (f : ∀ i, (Fin (s i) → A) → ℤ)
    (j : ∀ i, Fin (s i)) (hs : Short n s) (fs : FastN n e s)
    (hf : Fast n e (fun i => tabZ (f i))) (fj : FastN n e (fun i => (j i).val)) :
    Can n e (fun i => Fintype.card A ^ s i) (fun i => tabZ (fun x =>
      ∑ a, W (x (j i)) a * f i (Function.update x (j i) a))) := by
  apply tabZ_ok _ hs fs
  intro J p d x he hx
  have fk : FastN (n ∘ p) d (fun t => (j (p t)).val) := pullFast p he fj
  have fl : FastN (n ∘ p) d (s ∘ p) := pullFast p he fs
  have fv := hx.get (fun t => j (p t)) fk (hs.poly.comp p)
  apply fast_fixed_sum
  intro a
  exact (fv.toInt (fun u => W u a)).mul (tabZ_get (f := fun t => f (p t))
    (hs.comp p) fl (pullFast p he hf) (fast_update (hs.comp p) fl hx fk a))

private theorem square_ok [Nonempty A] (W : A → A → ℤ) (f : ∀ i, (Fin (s i) → A) → ℤ)
    (hs : Short n s) (fs : FastN n e s) (hf : Fast n e (fun i => tabZ (f i))) :
    Can n e (fun i => Fintype.card A ^ s i) (fun i => tabZ (kron W (f i))) := by
  let cost (i : I) := Fintype.card A ^ s i
  let state (i : I) (t : ℕ) := tabZ (stage (fun _ => W) (f i) t)
  have init : Fast n e (fun i => state i 0) := by
    apply hf.congr
    intro i
    exact congrArg tabZ (funext fun x => (stage_zero (fun _ => W) (f i) x).symm)
  let env (j : Idx s) := Val.pair (ext e s j) (state j.1 j.2.val)
  have body : Can (n ∘ Sigma.fst) env (cost ∘ Sigma.fst) (fun j => state j.1 (j.2.val+1)) := by
    have he : Fast (n ∘ Sigma.fst) env (e ∘ Sigma.fst) := Fast.fst (Can.fst _ _)
    have fj : FastN (n ∘ Sigma.fst) env (fun j => j.2.val) := Fast.snd (Can.fst _ _)
    apply (square_step W (fun j : Idx s => stage (fun _ => W) (f j.1) j.2.val)
      (fun j => j.2) (hs.comp Sigma.fst) (pullFast Sigma.fst he fs) (Can.snd _ _) fj).congr
    intro j
    exact congrArg tabZ (funext fun x => (stage_succ (fun _ => W) (f j.1) j.2 x).symm)
  apply ((Can.iterBound hs.poly fs state init (b := cost)
    (fun _ => pow_pos Fintype.card_pos _) body).mono (.mul hs.slow)).congr
  intro i
  apply congrArg tabZ
  funext y
  simp only [stage, row_full, kron]

private def pad {U : Type} [Nonempty A] [Nonempty B] (W : B → A → ℤ)
    (u : A ↪ U) (v : B ↪ U) (y x : U) : ℤ :=
  if u (Function.invFun u x) = x then W (Function.invFun v y) (Function.invFun u x) else 0

omit [Fintype B] in
private theorem pad_eq {U : Type} [Fintype U] [Nonempty A] [Nonempty B] (W : B → A → ℤ)
    (u : A ↪ U) (v : B ↪ U) {k : ℕ} (f : (Fin k → A) → ℤ) (y : Fin k → B) :
    kron (pad W u v) (fun x => f (Function.invFun u ∘ x)) (v ∘ y) = kron W f y := by
  symm
  unfold kron
  refine Fintype.sum_of_injective (fun x : Fin k → A => u ∘ x) ?_ _ _ ?_ ?_
  · exact fun _ _ h => funext fun t => u.injective (congrFun h t)
  · intro x hx
    have bad : ¬∀ t, u (Function.invFun u (x t)) = x t := fun h =>
      hx ⟨Function.invFun u ∘ x, funext h⟩
    obtain ⟨t, ht⟩ := not_forall.mp bad
    rw [Finset.prod_eq_zero (Finset.mem_univ t), zero_mul]
    simp [pad, ht]
  · intro x
    have hu := Function.leftInverse_invFun u.injective
    have hv := Function.leftInverse_invFun v.injective
    have he : Function.invFun u ∘ (u ∘ x) = x := funext fun t => hu (x t)
    simp only [he, pad, Function.comp_apply, hu _, hv _, if_true]

theorem kron_ok [Nonempty A] [Nonempty B] (W : B → A → ℤ)
    (f : ∀ i, (Fin (s i) → A) → ℤ) (hs : Short n s) (fs : FastN n e s)
    (hf : Fast n e (fun i => tabZ (f i))) :
    Can n e (fun i => max (Fintype.card A ^ s i) (Fintype.card B ^ s i))
      (fun i => tabZ (kron W (f i))) := by
  let U := Fin (max (Fintype.card A) (Fintype.card B))
  have hA : Fintype.card A ≤ Fintype.card U := by simp [U]
  have hB : Fintype.card B ≤ Fintype.card U := by simp [U]
  have : Nonempty U := Fintype.card_pos_iff.mp (Fintype.card_pos.trans_le hA)
  let u : A ↪ U := (Function.Embedding.nonempty_of_card_le hA).some
  let v : B ↪ U := (Function.Embedding.nonempty_of_card_le hB).some
  let input (i : I) (x : Fin (s i) → U) := f i (Function.invFun u ∘ x)
  let output (i : I) := kron (pad W u v) (input i)
  let env (i : I) := Val.pair (e i) (tabZ (input i))
  have fs' : FastN n env s := Fast.comp (Can.fst _ _) fs
  have forward := square_ok (pad W u v) input hs fs' (Can.snd _ _)
  have built : Can n e (fun i => Fintype.card U ^ s i) (fun i => .pair (e i) (tabZ (output i))) :=
    keep (serial (keep (tabZ_map (Function.invFun u) f hs fs hf)) forward)
  refine ((serial built ((tabZ_map v output hs (Fast.comp (Can.fst _ _) fs) (Can.snd _ _)).le
    (fun i => Nat.pow_le_pow_left hB (s i)))).le ?_).congr ?_
  · intro i
    simp only [U, Fintype.card_fin]
    rcases le_total (Fintype.card A) (Fintype.card B) with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h]; exact le_max_left _ _
  · intro i
    exact congrArg tabZ (funext (pad_eq W u v (f i)))

end Boost.Offset
