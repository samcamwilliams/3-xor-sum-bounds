/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.BridgeJob

noncomputable section
open scoped Classical
namespace Boost.Offset.Bridge

variable {p a b w c B : ℕ} [NeZero p] {I : Type} {n d s j t len : I → ℕ} {e : I → Val}
  {H : ∀ i, Rows p ((a+b+w)*s i) (d i)} {G : ∀ i, Rows p (j i) (d i)}
  {T : ∀ i, Trial (n i) (d i)}

def Readable (n : I → ℕ) (e : I → Val) {T : ∀ i, Trial (n i) (d i)}
    (F : ∀ i, Request p (n i) ((a+b)*s i) → Val) : Prop :=
  ∀ ⦃J : Type⦄ (u : J → I) {env : J → Val} (q : ∀ l, Request p (n (u l)) ((a+b)*s (u l))),
    Fast (n ∘ u) env (e ∘ u) → FastN (n ∘ u) env (fun l => (q l).1.val) →
    FastV (n ∘ u) env (fun l => (q l).2) → (∀ l, (q l).1 ∈ (T (u l)).Us) →
    Fast (n ∘ u) env (fun l => F (u l) (q l))

theorem single {f g : ∀ i, Fin (n i) → ℤ}
    (h : Oracle (Head p a b) (Block p w) (Block p c) B) (hb : 0 < B)
    (ht : Ready n d e T) (hh : MatrixOK n d e (fun i => (a+b+w)*s i) H) (hg : MatrixOK n d e j G)
    (hs : Short n s) (fs : FastN n e s) (hu : ∀ i, Unique (T i) (H i)) (hj : ∀ i, j i ≤ c*s i)
    (hn : ∀ i, n i ≤ B^s i) (hc : ∀ i, p^(w*s i)*B^s i ≤ t i)
    (ff : FastZ (n ∘ Sigma.fst) (ext e n) (fun z => f z.1 z.2))
    (pf : Poly (n ∘ Sigma.fst) (fun z : Idx n => (f z.1 z.2).natAbs))
    (fg : FastZ (n ∘ Sigma.fst) (ext e n) (fun z => g z.1 z.2))
    (pg : Poly (n ∘ Sigma.fst) (fun z : Idx n => (g z.1 z.2).natAbs)) :
    ∃ env : I → Val, Can n e t env ∧ Readable n env (T := T)
      (fun i q => .num (channel (T i) (H i) (G i) q (f i) (g i))) := by
  let m i := Fintype.card (Block p w) ^ s i
  have pm : Poly n m := hs.pow _
  have fm : FastN n e m := (FastN.const _).pow fs hs.slow
  let v := (Sigma.fst : Idx m → I)
  let z := fun l : Idx m => Radix.all (A := Block p w) (s l.1) l.2
  have he : Fast (n ∘ v) (ext e m) (e ∘ v) := Can.fst _ _
  have fs' : FastN (n ∘ v) (ext e m) (s ∘ v) := Fast.extend fs m
  have fz : FastV (n ∘ v) (ext e m) z := Radix.all_fast (hs.comp v) fs' (k := fun l => l.2) FastN.idx
  let r : Idx (n ∘ v) → Idx n := fun l => ⟨l.1.1,l.2⟩
  have he' : Fast (n ∘ v ∘ Sigma.fst) (ext (ext e m) (n ∘ v)) (ext e n ∘ r) :=
    Fast.pair (Fast.extend he _) (FastN.idx (n := n ∘ v) (e := ext e m) (len := n ∘ v))
  obtain ⟨P,cp,ep,hp⟩ := prepare (f := fun l => f (v l)) (g := fun l => g (v l)) c
    (ht.pull v he) (hh.pull v he) (hg.pull v he) (hs.comp v) fs' (fun l => hu (v l))
    (Tensor.pullFast r he' ff) (pf.comp r) (Tensor.pullFast r he' fg) (pg.comp r) fz
  obtain ⟨D,cd,hd⟩ := h _ (hs.comp v) (Fast.comp ep fs') hp
  have run : Can (n ∘ v) (ext e m) ((fun i => B^s i) ∘ v) D :=
    Tensor.serial (cp.le (fun l => hn (v l))) cd
  let tab i := Val.tab (fun k : Fin (m i) => D ⟨i,k⟩)
  have ct : Can n e t tab := (Can.tabBound (b := fun i => B^s i) pm fm
    (fun i k => D ⟨i,k⟩) (fun _ => Nat.pow_pos hb) run).le fun i => by
      simpa only [m,Block,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul] using hc i
  refine ⟨_,Tensor.keep ct,?_⟩
  intro J u env q henv fq fx hq
  have back : Fast (n ∘ u) env (e ∘ u) := Fast.fst henv
  have hs'' := hs.comp u
  have fs'' : FastN (n ∘ u) env (s ∘ u) := Tensor.pullFast u back fs
  let tix : J → Idx n := fun l => ⟨u l,(q l).1⟩
  have htix : Fast (n ∘ u) env (ext e n ∘ tix) := Fast.pair back fq
  have hv := Tensor.pullFast tix htix (ht.target.hash_fast ht.short ht.width hh)
  obtain ⟨hX,hZ⟩ := fast_split (a := a+b) (b := w) hs'' fs''
    (x := fun l => hash (H (u l)) ((T (u l)).U (q l).1)) hv
  let z' l := Z (T (u l)) (H (u l)) (q l).1
  have fz' : FastV (n ∘ u) env z' := fast_pack hs'' fs'' hZ
  let rank l := (Radix.all (s (u l))).symm (z' l)
  let idx : J → Idx m := fun l => ⟨u l,rank l⟩
  have fd : Fast (n ∘ u) env (D ∘ idx) := Fast.get (len := m ∘ u)
    (f := fun l k => D ⟨u l,k⟩) (Fast.snd henv) rank
    (Radix.rank_fast hs'' fs'' fz') (pm.comp u)
  have fl := fast_front hs'' fs'' fx
  have fr := FastV.sub hs'' fs'' (fast_front hs'' fs'' hX) fl
  apply (hd idx (fun l => front (q l).2) (fun l => X (T (u l)) (H (u l)) (q l).1 - front (q l).2)
    fd fl fr).congr
  intro l
  have zeq : z (idx l) = z' l := (Radix.all _).apply_symm_apply _
  change Val.num ((job c (T (u l)) (H (u l)) (G (u l)) (f (u l)) (g (u l)) (z (idx l))).count
    (front (q l).2) (X (T (u l)) (H (u l)) (q l).1 - front (q l).2)) = _
  rw [zeq]
  exact congrArg Val.num (count_eq _ _ _ (hj (u l)) (hu (u l)) (q l) (hq l) _ _)

theorem many {f g : ∀ i, Fin (len i) → Fin (n i) → ℤ}
    (h : Oracle (Head p a b) (Block p w) (Block p c) B) (hb : 0 < B)
    (ht : Ready n d e T) (hh : MatrixOK n d e (fun i => (a+b+w)*s i) H) (hg : MatrixOK n d e j G)
    (hs : Short n s) (fs : FastN n e s) (hu : ∀ i, Unique (T i) (H i)) (hj : ∀ i, j i ≤ c*s i)
    (hn : ∀ i, n i ≤ B^s i) (hc : ∀ i, p^(w*s i)*B^s i ≤ t i)
    (sl : Slow n len) (fl : FastN n e len) (ff : Weights n len e f) (fg : Weights n len e g) :
    ∃ env : I → Val, Can n e t env ∧ Fast n env e ∧ Readable n env (T := T)
      (fun i q => answers (T i) (H i) (G i) q (f i) (g i)) := by
  let v := (Sigma.fst : Idx len → I)
  have he : Fast (n ∘ v) (ext e len) (e ∘ v) := Can.fst _ _
  obtain ⟨D,cd,hd⟩ := single (t := t ∘ v) (f := fun l => f l.1 l.2) (g := fun l => g l.1 l.2)
    h hb (ht.pull v he) (hh.pull v he) (hg.pull v he) (hs.comp v) (Fast.extend fs len)
    (fun l => hu (v l)) (fun l => hj (v l)) (fun l => hn (v l)) (fun l => hc (v l))
    ff.fast ff.poly fg.fast fg.poly
  have htpos : ∀ i, 0 < t i := fun i => (Nat.mul_pos (Nat.pow_pos (NeZero.pos p))
    (Nat.pow_pos hb)).trans_le (hc i)
  have ct := (Can.tabBound sl.poly fl (fun i k => D ⟨i,k⟩) htpos cd).mono (Within.mul sl)
  refine ⟨_,Tensor.keep ct,Can.fst _ _,?_⟩
  intro J u env q henv fq fx hq
  let l := len ∘ u
  have fl' : FastN (n ∘ u) env l := Tensor.pullFast u (Fast.fst henv) fl
  refine Fast.tab fl' (sl.comp u) (fun i k => .num
    (channel (T (u i)) (H (u i)) (G (u i)) (q i) (f (u i) k) (g (u i) k))) ?_
  let idx : Idx l → Idx len := fun z => ⟨u z.1,z.2⟩
  have fd : Fast (n ∘ u ∘ Sigma.fst) (ext env l) (D ∘ idx) :=
    Fast.get (len := l ∘ Sigma.fst) (f := fun z k => D ⟨u z.1,k⟩)
      (Fast.extend (Fast.snd henv) l) (fun z => z.2) FastN.idx ((sl.poly.comp u).comp Sigma.fst)
  exact hd idx (fun z => q z.1) fd (Fast.extend fq l) (Fast.extend fx l) (fun z => hq z.1)

end Boost.Offset.Bridge
