/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.Bridge
import Submission.Joint.Batch

noncomputable section
open scoped Classical
namespace Boost.Joint.Final
open Offset
open Offset.Bridge (Head Readable prepare job fast_split Z fast_pack fast_front front X count_eq)

variable {p a b w c B : ℕ} [NeZero p] {I : Type} {n d s j t len : I → ℕ} {e : I → Val}
  {H : ∀ i, Rows p ((a+b+w)*s i) (d i)} {G : ∀ i, Rows p (j i) (d i)}
  {T : ∀ i, Trial (n i) (d i)}

theorem single {f g : ∀ i, Fin (n i) → ℤ}
    (h : JointOracle (Head p a b) (Bridge.Block p w) (Bridge.Block p c) B) (hb : 0 < B)
    (ht : Ready n d e T) (hh : MatrixOK n d e (fun i => (a+b+w)*s i) H) (hg : MatrixOK n d e j G)
    (hs : Short n s) (fs : FastN n e s) (hu : ∀ i, Offset.Unique (T i) (H i)) (hj : ∀ i, j i ≤ c*s i)
    (hn : ∀ i, n i ≤ B^s i) (hc : ∀ i, p^(w*s i)*B^s i ≤ t i)
    (ff : FastZ (n ∘ Sigma.fst) (ext e n) (fun z => f z.1 z.2))
    (pf : Poly (n ∘ Sigma.fst) (fun z : Idx n => (f z.1 z.2).natAbs))
    (fg : FastZ (n ∘ Sigma.fst) (ext e n) (fun z => g z.1 z.2))
    (pg : Poly (n ∘ Sigma.fst) (fun z : Idx n => (g z.1 z.2).natAbs)) :
    ∃ env : I → Val, Can n e t env ∧ Readable n env (T := T)
      (fun i q => .num (Offset.channel (T i) (H i) (G i) q (f i) (g i))) := by
  let m i := Fintype.card (Bridge.Block p w) ^ s i
  have pm : Poly n m := hs.pow _
  have fm : FastN n e m := (FastN.const _).pow fs hs.slow
  let v := (Sigma.fst : Idx m → I)
  let z := fun l : Idx m => Radix.all (A := Bridge.Block p w) (s l.1) l.2
  have he : Fast (n ∘ v) (ext e m) (e ∘ v) := Can.fst _ _
  have fs' : FastN (n ∘ v) (ext e m) (s ∘ v) := Fast.extend fs m
  have fz : FastV (n ∘ v) (ext e m) z := Radix.all_fast (hs.comp v) fs' (k := fun l => l.2) FastN.idx
  let r : Idx (n ∘ v) → Idx n := fun l => ⟨l.1.1,l.2⟩
  have he' : Fast (n ∘ v ∘ Sigma.fst) (ext (ext e m) (n ∘ v)) (ext e n ∘ r) :=
    Fast.pair (Fast.extend he _) (FastN.idx (n := n ∘ v) (e := ext e m) (len := n ∘ v))
  obtain ⟨P,cp,_,hp⟩ := prepare (f := fun l => f (v l)) (g := fun l => g (v l)) c
    (ht.pull v he) (hh.pull v he) (hg.pull v he) (hs.comp v) fs' (fun l => hu (v l))
    (Tensor.pullFast r he' ff) (pf.comp r) (Tensor.pullFast r he' fg) (pg.comp r) fz
  let tab i := (e i).pair (.tab (fun k : Fin (m i) => P ⟨i,k⟩))
  have ct : Can n e t tab := Tensor.keep ((Can.tabBound (b := fun i => B^s i) pm fm
    (fun i k => P ⟨i,k⟩) (fun _ => Nat.pow_pos hb) (cp.le (fun l => hn (v l)))).le fun i => by
      simpa only [m,Bridge.Block,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul] using hc i)
  have fsTab : FastN n tab s := Fast.comp (Can.fst _ _) fs
  let jobs i := job c (T i) (H i) (G i) (f i) (g i)
  have good : JobsOK n tab jobs := by
    constructor
    · intro J u env word henv fw
      let rank l := (Radix.all (s (u l))).symm (word l)
      let idx : J → Idx m := fun l => ⟨u l,rank l⟩
      have fp : Fast (n ∘ u) env (P ∘ idx) := Fast.get (len := m ∘ u)
        (f := fun l k => P ⟨u l,k⟩) (Fast.snd henv) rank
        (Radix.rank_fast (hs.comp u) (Tensor.pullFast u henv fsTab) fw) (pm.comp u)
      have eq : (fun l => jobs (u l) (z (idx l))) = (fun l => jobs (u l) (word l)) :=
        funext fun l => congrArg (jobs (u l)) ((Radix.all _).apply_symm_apply _)
      rw [← eq]
      exact hp.pull idx fp
    · intros; rfl
    · intro i word y x
      simp only [jobs,job,zero_sub,neg_sub]
    · intros; rfl
    · intro i word y x
      simp only [jobs,job,zero_sub,neg_sub]
  obtain ⟨D,cd,hd⟩ := h jobs hs fsTab good
  have run : Can n e t D := Tensor.serial ct (cd.le fun i => by
    simpa only [Bridge.Block,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul] using hc i)
  refine ⟨_,Tensor.keep run,?_⟩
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
  have fl := fast_front hs'' fs'' fx
  have fr := FastV.sub hs'' fs'' (fast_front hs'' fs'' hX) fl
  apply (hd u z' (Fast.snd henv) fz' id (fun l => front (q l).2)
    (fun l => X (T (u l)) (H (u l)) (q l).1 - front (q l).2) Can.id fl fr).congr
  intro l
  exact congrArg Val.num (count_eq _ _ _ (hj (u l)) (hu (u l)) (q l) (hq l) _ _)

theorem many {f g : ∀ i, Fin (len i) → Fin (n i) → ℤ}
    (h : JointOracle (Head p a b) (Bridge.Block p w) (Bridge.Block p c) B) (hb : 0 < B)
    (ht : Ready n d e T) (hh : MatrixOK n d e (fun i => (a+b+w)*s i) H) (hg : MatrixOK n d e j G)
    (hs : Short n s) (fs : FastN n e s) (hu : ∀ i, Offset.Unique (T i) (H i)) (hj : ∀ i, j i ≤ c*s i)
    (hn : ∀ i, n i ≤ B^s i) (hc : ∀ i, p^(w*s i)*B^s i ≤ t i)
    (sl : Slow n len) (fl : FastN n e len) (ff : Weights n len e f) (fg : Weights n len e g) :
    ∃ env : I → Val, Can n e t env ∧ Fast n env e ∧ Readable n env (T := T)
      (fun i q => Offset.answers (T i) (H i) (G i) q (f i) (g i)) := by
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
    (Offset.channel (T (u i)) (H (u i)) (G (u i)) (q i) (f (u i) k) (g (u i) k))) ?_
  let idx : Idx l → Idx len := fun z => ⟨u z.1,z.2⟩
  have fd : Fast (n ∘ u ∘ Sigma.fst) (ext env l) (D ∘ idx) :=
    Fast.get (len := l ∘ Sigma.fst) (f := fun z k => D ⟨u z.1,k⟩)
      (Fast.extend (Fast.snd henv) l) (fun z => z.2) FastN.idx ((sl.poly.comp u).comp Sigma.fst)
  exact hd idx (fun z => q z.1) fd (Fast.extend fq l) (Fast.extend fx l) (fun z => hq z.1)

theorem batch_ok (p g u₁ u₂ w c b : ℕ) [Fact p.Prime] (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (hsafe : ∀ n d s t, P n d ((u₁+u₂+w)*s) s t →
      n ≤ b^s ∧ p^(w*s)*b^s ≤ t ∧ n*p^((u₁+u₂)*s) ≤ t)
    (hb : 0 < b) (h : JointOracle ((Fin u₁ → ZMod p) × (Fin u₂ → ZMod p))
      (Fin w → ZMod p) (Fin c → ZMod p) b) : Offset.BatchOK p g (u₁+u₂) w c P := by
  intro I n d j s t len e T H G f r post ht hh hg hs fs hj hp _ hu sl fl ff fr hpost
  have safe := fun i => hsafe _ _ _ _ (hp i)
  obtain ⟨env,ce,he,hr⟩ := many (t := t) h hb ht hh hg hs fs hu hj
    (fun i => (safe i).1) (fun i => (safe i).2.1) sl fl ff fr
  exact Tensor.serial ce (Bridge.finish _ post he hr ht hs fs (fun i => (safe i).2.2) hpost)

end Boost.Joint.Final
