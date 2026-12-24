/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.IsolateTrial
import Submission.Offset.JoinGroup

noncomputable section
open scoped Classical
namespace Boost.Offset

variable {p g : ℕ} [Fact p.Prime] {P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}

namespace Isolation

variable {I : Type} {n d k s t : I → ℕ} {e : I → Val}

theorem prepare (T : ∀ i, Trial (n i) (d i)) (G : ∀ i, Rows p (k i) (d i))
    (ht : Ready n d e T) (hg : MatrixOK n d e k G) :
    ∃ env : I → Val, Can n e n env ∧ Fast n env e ∧
      Ready n d env (fun i => core (T i) (G i)) ∧ Ready n d env (fun i => left (T i) (G i)) ∧
      Ready n d env (fun i => right (T i) (G i)) ∧ Ready n d env (fun i => target (T i) (G i)) := by
  obtain ⟨L,cl,ml,rl⟩ := split_feed join_group ht.left ht.short ht.width hg
  obtain ⟨R,cr,mr,rr⟩ := split_feed join_group ht.right ht.short ht.width hg
  obtain ⟨U,cu,mu,ru⟩ := split_feed join_group ht.target ht.short ht.width hg
  let env := fun i => (e i).pair ((L i).pair ((R i).pair (U i)))
  have he : Fast n env e := Can.fst _ _
  have hl : Fast n env L := Fast.fst (Can.snd _ _)
  have hr : Fast n env R := Fast.fst (Fast.snd (Can.snd _ _))
  have hu : Fast n env U := Fast.snd (Fast.snd (Can.snd _ _))
  have ht' : Ready n d env T := ht.pull id he
  exact ⟨env,Tensor.keep (Tensor.parallel cl (Tensor.parallel cr cu)),he,
    ⟨ht'.short,ht'.width,ml.pull id hl,mr.pull id hr,mu.pull id hu⟩,
    ⟨ht'.short,ht'.width,rl.pull id hl,ht'.right,ht'.target⟩,
    ⟨ht'.short,ht'.width,ht'.left,rr.pull id hr,ht'.target⟩,
    ⟨ht'.short,ht'.width,ht'.left,ht'.right,ru.pull id hu⟩⟩

theorem combine (T : ∀ i, Trial (n i) (d i)) (G : ∀ i, Rows p (k i) (d i))
    (reg : ∀ i, Regular (T i) p g)
    (hm : Can n e t (fun i => (core (T i) (G i)).out))
    (hl : Can n e t (fun i => (left (T i) (G i)).out))
    (hr : Can n e t (fun i => (right (T i) (G i)).out))
    (hu : Can n e t (fun i => (target (T i) (G i)).out)) :
    Can n e t (fun i => (T i).out) := by
  have hru := Prune.can_or (P := fun i => (right (T i) (G i)).yes)
    (Q := fun i => (target (T i) (G i)).yes) hr hu
  have hlru := Prune.can_or (P := fun i => (left (T i) (G i)).yes) hl hru
  apply (Prune.can_or (P := fun i => (core (T i) (G i)).yes) hm hlru).congr
  intro i
  exact congrArg Prune.flag (propext (cover (T i) (G i) (reg i)).symm)

theorem recurse (iso : IsolatedOK p g P) (hp : 2*g < p) (R : ℕ) (b : I → ℕ)
    (sk : Short n k) (ss : Short n s) (pred : ∀ i, P (n i) (d i) (k i) (s i) (t i))
    (nt : ∀ i, n i ≤ t i) (safe : ∀ i, n i * 8^(k i) * b i ≤ p^(k i))
    (T : ∀ i, Trial (n i) (d i)) (ht : Ready n d e T) (fk : FastN n e k) (fs : FastN n e s)
    (reg : ∀ i, Regular (T i) p g) (size : ∀ i, volume (T i) < b i ^ R) :
    Can n e t (fun i => (T i).out) := by
  induction R generalizing e T with
  | zero =>
    apply (Fast.any (Can.const 0) t).congr
    intro i
    have no : ¬(T i).yes := by
      intro h
      have := size i
      rw [pow_zero] at this
      exact this.not_ge (volume_pos _ h)
    simp [Trial.out,no]
  | succ r ih =>
    obtain ⟨M,ok⟩ := menu_exists p 1
    let G := fun i => rows (T i) (M (d i)) (k i)
    let init := fun i => (e i).pair (matrix (G i))
    have ci : Can n e n init := Tensor.keep (rows_can ok T ht sk fk)
    have hi : Fast n init e := Can.fst _ _
    have hg : MatrixOK n d init k G := ⟨sk,Fast.comp hi fk,Can.snd _ _⟩
    obtain ⟨env,ce,he,hm,hl,hr,hu⟩ := prepare T G (ht.pull id hi) hg
    have back := Fast.comp he hi
    have fk' := Fast.comp back fk
    have fs' := Fast.comp back fs
    have small := fun i => next_volume (T i) (G i) (size i)
      (shrink (T i) (M (d i)) hp (reg i) _ _ (safe i))
    refine Tensor.serial ((Tensor.serial ci ce).le nt) (combine T G reg ?_ ?_ ?_ ?_)
    · exact iso _ G hm (hg.pull id he) ss fs' pred (fun i => regular_core _ _ (reg i))
        (fun i => unique_core _ _)
    · exact ih _ hl fk' fs' (fun i => regular_left _ _ (reg i)) (fun i => (small i).1)
    · exact ih _ hr fk' fs' (fun i => regular_right _ _ (reg i)) (fun i => (small i).2.1)
    · exact ih _ hu fk' fs' (fun i => regular_target _ _ (reg i)) (fun i => (small i).2.2)

end Isolation

theorem isolate (iso : IsolatedOK p g P) (R : ℕ) (hp : 2*g < p)
    {I : Type} {n d k s t : I → ℕ} {e : I → Val} (T : ∀ i, Trial (n i) (d i))
    (ht : Ready n d e T) (sk : Short n k) (fk : FastN n e k) (ss : Short n s) (fs : FastN n e s)
    (pred : ∀ i, P (n i) (d i) (k i) (s i) (t i)) (reg : ∀ i, Regular (T i) p g)
    (nt : ∀ i, n i ≤ t i) (safe : ∀ i, ∃ b, n i * 8^(k i) * b ≤ p^(k i) ∧ (n i)^3 < b^R) :
    Can n e t (fun i => (T i).out) := by
  choose b hb hv using safe
  exact Isolation.recurse iso hp R b sk ss pred nt hb T ht fk fs reg
    (fun i => (Isolation.volume_le _).trans_lt (hv i))

#print axioms isolate

end Boost.Offset
