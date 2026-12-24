/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.BridgeMath

noncomputable section
open scoped Classical
open Finset
namespace Boost.Offset.Bridge

variable {p a b w c : ℕ} [NeZero p] {I : Type} {n d s j : I → ℕ} {e : I → Val}
  {S : ∀ i, Finset (Fin (n i))} {V : ∀ i, Fin (n i) → Fin (d i) → ℤ}
  {v f g : ∀ i, Fin (n i) → ℤ} {H : ∀ i, Rows p ((a+b+w)*s i) (d i)}
  {G : ∀ i, Rows p (j i) (d i)} {T : ∀ i, Trial (n i) (d i)}

theorem side (c : ℕ) (hf : Feed n d e S V v) (sd : Short n d) (fd : FastN n e d)
    (hh : MatrixOK n d e (fun i => (a+b+w)*s i) H) (hg : MatrixOK n d e j G)
    (hs : Short n s) (fs : FastN n e s) (hu : ∀ i, Set.InjOn (hash (H i) ∘ V i) ↑(S i))
    (fw : FastZ (n ∘ Sigma.fst) (ext e n) (fun z => f z.1 z.2)) :
    ∃ env : I → Val, Can n e n env ∧
      TableOK n env (fun i (x : Wrd (Head p a b) (s i)) (u : Wrd (Block p w) (s i)) =>
        vec (fetch (S i) (keys (H i) (V i)) (colors c (s i) (G i) (V i)) 0 (addr x u))) ∧
      TableOK n env (fun i (x : Wrd (Head p a b) (s i)) (u : Wrd (Block p w) (s i)) =>
        .num (fetch (S i) (keys (H i) (V i)) (f i) 0 (addr x u))) := by
  let K i := keys (H i) (V i)
  let F i := colors c (s i) (G i) (V i)
  let A i := dict (S i) (K i)
  let env i := (e i).pair (A i)
  let q := (Sigma.fst : Idx n → I)
  have hs' := hs.comp q
  have fs' : FastN (n ∘ q) (ext e n) (s ∘ q) := Fast.extend fs n
  obtain ⟨hl,hr⟩ := fast_split hs' fs' (hf.hash_fast sd fd hh)
  have fk : FastN (n ∘ q) (ext e n) (fun z => K z.1 z.2) :=
    fast_addr hs' fs' (fast_front hs' fs' hl) (fast_pack hs' fs' hr)
  have pk : Poly (n ∘ q) (fun z => K z.1 z.2) :=
    poly_addr hs' (fun z => front (pref (hash (H z.1) (V z.1 z.2))))
      (fun z => pack (suff (hash (H z.1) (V z.1 z.2))))
  have ca : Can n e n A := dict_can (K := K) hf.mask fk pk (fun i => keys_inj (hu i))
  have fc : FastV (n ∘ q) (ext e n) (s := s ∘ q) (fun z => F z.1 z.2) :=
    fast_paint c hs' fs' (hg.short.comp q) (Fast.extend hg.len n) (hf.hash_fast sd fd hg)
  refine ⟨env,Tensor.keep ca,?_,?_⟩
  · intro J u env' x y he hx hy
    have fe : Fast (n ∘ u) env' (e ∘ u) := Fast.fst he
    have fz := fast_addr (hs.comp u) (Tensor.pullFast u fe fs) hx hy
    exact fetch_fast (S := S) (K := K) (A := fun i => Wrd (Block p c) (s i))
      (fun _ => vec) F (fun _ => 0) fc (FastV.const hs fs (0 : Block p c)) u _ fe
      (Fast.snd he) fz (poly_addr (hs.comp u) x y)
  · intro J u env' x y he hx hy
    have fe : Fast (n ∘ u) env' (e ∘ u) := Fast.fst he
    have fz := fast_addr (hs.comp u) (Tensor.pullFast u fe fs) hx hy
    exact fetch_fast (S := S) (K := K) (A := fun _ => ℤ)
      (fun _ => Val.num) f (fun _ => 0) fw (Can.const 0) u _ fe
      (Fast.snd he) fz (poly_addr (hs.comp u) x y)

private theorem bound_one (hf : Poly (n ∘ Sigma.fst) (fun z : Idx n => (f z.1 z.2).natAbs)) :
    ∃ h, Poly n h ∧ ∀ (i : I) (A : Finset (Fin (n i))) (K : Fin (n i) → ℕ) (z : ℕ),
      (fetch A K (f i) 0 z).natAbs ≤ h i := by
  obtain ⟨k,hk⟩ := hf
  refine ⟨fun i => (n i + 2)^k,⟨k,fun _ => le_rfl⟩,?_⟩
  intro i A K z
  unfold fetch
  split
  · exact hk ⟨i,_⟩
  · simp

theorem prepare (c : ℕ) (ht : Ready n d e T)
    (hh : MatrixOK n d e (fun i => (a+b+w)*s i) H) (hg : MatrixOK n d e j G)
    (hs : Short n s) (fs : FastN n e s) (hu : ∀ i, Unique (T i) (H i))
    (ff : FastZ (n ∘ Sigma.fst) (ext e n) (fun z => f z.1 z.2))
    (pf : Poly (n ∘ Sigma.fst) (fun z : Idx n => (f z.1 z.2).natAbs))
    (fg : FastZ (n ∘ Sigma.fst) (ext e n) (fun z => g z.1 z.2))
    (pg : Poly (n ∘ Sigma.fst) (fun z : Idx n => (g z.1 z.2).natAbs))
    {z : ∀ i, Wrd (Block p w) (s i)} (fz : FastV n e z) :
    ∃ env : I → Val, Can n e n env ∧ Fast n env e ∧
      JobOK n env (fun i => job c (T i) (H i) (G i) (f i) (g i) (z i)) := by
  obtain ⟨L,cl,fl,wl⟩ := side (f := f) c ht.left ht.short ht.width hh hg hs fs
    (fun i => (hu i).1) ff
  obtain ⟨R,cr,fr,wr⟩ := side (f := g) c ht.right ht.short ht.width hh hg hs fs
    (fun i => (hu i).2.1) fg
  obtain ⟨U,cu,fu,_⟩ := side (f := fun i => (T i).u) c ht.target ht.short ht.width hh hg hs fs
    (fun i => (hu i).2.2) ht.target.mode
  let env i := (e i).pair ((L i).pair ((R i).pair (U i)))
  have he : Fast n env e := Can.fst _ _
  have hl : Fast n env L := Fast.fst (Can.snd _ _)
  have hr : Fast n env R := Fast.fst (Fast.snd (Can.snd _ _))
  have hv : Fast n env U := Fast.snd (Fast.snd (Can.snd _ _))
  refine ⟨env,Tensor.keep (Tensor.parallel cl (Tensor.parallel cr cu)),he,
    fl.pull id hl,?_,wl.pull id hl,?_,?_,?_⟩
  · intro J u d' x y h hx hy
    have h' := Tensor.pullFast u h he
    exact fr u x _ (Tensor.pullFast u h hr) hx
      (FastV.sub (hs.comp u) (Tensor.pullFast u h' fs) (Tensor.pullFast u h' fz) hy)
  · intro J u d' x y h hx hy
    have h' := Tensor.pullFast u h he
    exact wr u x _ (Tensor.pullFast u h hr) hx
      (FastV.sub (hs.comp u) (Tensor.pullFast u h' fs) (Tensor.pullFast u h' fz) hy)
  · intro J u d' x h hx
    exact fu u x _ (Tensor.pullFast u h hv) hx (Tensor.pullFast u (Tensor.pullFast u h he) fz)
  · obtain ⟨l,pl,bl⟩ := bound_one (f := f) pf
    obtain ⟨r,pr,br⟩ := bound_one (f := g) pg
    exact ⟨_,pl.add pr,fun i _ _ => ⟨(bl i _ _ _).trans (Nat.le_add_right _ _),
      (br i _ _ _).trans (Nat.le_add_left _ _)⟩⟩

end Boost.Offset.Bridge
