/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.IsolateRows
import Submission.Offset.JoinDefs

noncomputable section
open scoped Classical
open Finset
namespace Boost.Offset.Isolation

section
variable {n d p k : ℕ} [NeZero p]
  (G : Rows p k d) (S : Finset (Fin n)) (V : Fin n → Fin d → ℤ)

def key (a : Fin n) := if a ∈ S then Radix.code (hash G (V a)) + 1 else 0

def mainSet := S.filter (fun a => groupRank (key G S V) a = 0)

def removed := (clashes G S V).image Prod.fst

theorem main_sub : mainSet G S V ⊆ S := filter_subset _ _

theorem main_inj : Set.InjOn (hash G ∘ V) ↑(mainSet G S V) := by
  intro a ha b hb he
  obtain ⟨ha,ra⟩ := mem_filter.mp ha
  obtain ⟨hb,rb⟩ := mem_filter.mp hb
  change hash G (V a) = hash G (V b) at he
  have hk : key G S V a = key G S V b := by simp [key,ha,hb,he]
  rcases lt_trichotomy a b with h|h|h
  · exact ((groupRank_strict _ hk h).ne (ra.trans rb.symm)).elim
  · exact h
  · exact ((groupRank_strict _ hk.symm h).ne (rb.trans ra.symm)).elim

theorem representative (w : Fin n → ℤ) (hw : ∀ a ∈ S, ∀ b ∈ S, V a = V b → w a = w b)
    (a : Fin n) (ha : a ∈ S) (hn : a ∉ removed G S V) :
    ∃ b ∈ mainSet G S V, w a = w b := by
  let x := key G S V
  let r : Fin (groupSize x (x a)) := ⟨0, Nat.zero_le _ |>.trans_lt (groupRank_lt x a)⟩
  let b := (groupIndex x (x a)).symm r
  have hr : groupRank x b.val = 0 := congrArg Fin.val ((groupIndex x (x a)).apply_symm_apply r)
  have he : key G S V b.val = key G S V a := b.property
  have hb : b.val ∈ S := by
    by_contra h
    simp [key,h,ha] at he
  refine ⟨b.val,mem_filter.mpr ⟨hb,hr⟩, hw a ha _ hb ?_⟩
  have hh : hash G (V b.val) = hash G (V a) := by
    apply Radix.code_injective
    simpa only [key,if_pos hb,if_pos ha,Nat.add_right_cancel_iff] using he
  by_contra hne
  exact hn (mem_image.mpr ⟨(a,b.val),mem_clashes.mpr ⟨⟨ha,hb⟩,hne,hh.symm⟩,rfl⟩)

end

variable {I : Type} {n d k : I → ℕ} {e : I → Val}
  {S : ∀ i, Finset (Fin (n i))} {V : ∀ i, Fin (n i) → Fin (d i) → ℤ}
  {w : ∀ i, Fin (n i) → ℤ} {p : ℕ} [NeZero p] {G : ∀ i, Rows p (k i) (d i)}

theorem split_feed (build : GroupBuild) (hf : Feed n d e S V w) (sd : Short n d)
    (fd : FastN n e d) (hg : MatrixOK n d e k G) :
    ∃ env : I → Val, Can n e n env ∧
      Feed n d env (fun i => mainSet (G i) (S i) (V i)) V w ∧
      Feed n d env (fun i => removed (G i) (S i) (V i)) V w := by
  let x := fun i => key (G i) (S i) (V i)
  have fc := Radix.code_fast (hg.short.comp Sigma.fst) (Fast.extend hg.len n) (hf.hash_fast sd fd hg)
  have fx : FastN (n ∘ Sigma.fst) (ext e n) (fun j => x j.1 j.2) :=
    hf.mask.iteN (fc.add (.const 1)) (.const 0)
  have pc := Radix.code_poly (hg.short.comp (Sigma.fst : Idx n → I))
    (fun j => hash (G j.1) (V j.1 j.2))
  have px : Poly (n ∘ Sigma.fst) (fun j : Idx n => x j.1 j.2) := by
    apply (pc.add (.const 1)).mono
    intro j
    simp only [x,key]
    split <;> simp
  obtain ⟨D,hd,hgroup⟩ := build x Can.size (Poly.self n) fx px
  let tab := fun i => Val.tab fun a => .nat (Prune.degree (G i) (S i) (V i) a)
  let env := fun i => (e i).pair ((D i).pair (tab i))
  have hf' : Feed n d env S V w := hf.pull id (Can.fst _ _)
  have ft : Fast n env tab := Fast.snd (Can.snd _ _)
  have fd' : Fast n env D := Fast.fst (Can.snd _ _)
  have fr := hgroup.rank (Sigma.fst : Idx n → I) (Fast.extend fd' n) (fun j => j.2) FastN.idx
  have pr : Poly (n ∘ Sigma.fst) (fun j : Idx n => groupRank (x j.1) j.2) :=
    ((Poly.self n).comp Sigma.fst).mono fun j =>
      (groupRank_lt _ _).le.trans (groupSize_le _ _)
  refine ⟨env,Tensor.keep (Tensor.parallel hd (Prune.degree_can hf sd fd hg)),
    ⟨?_,hf'.digit,hf'.small,hf'.mode,hf'.poly⟩,
    ⟨Prune.removed_fast (G := G) (S := S) (V := V) ft,hf'.digit,hf'.small,hf'.mode,hf'.poly⟩⟩
  apply (hf'.mask.and (fr.eq (.const 0) pr (.const 0))).congr
  intro j
  simp only [x,mainSet,mem_filter]
  split_ifs <;> rfl

end Boost.Offset.Isolation
