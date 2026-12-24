/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.JoinFlat

noncomputable section
open scoped Classical
namespace Boost.Offset
open Finset

namespace Join

variable {a b : ℕ} (x : Fin a → ℕ) (y : Fin b → ℕ)

def widths (u : Fin a) := groupSize y (x u)

def count := ∑ u, widths x y u

def left (r : Fin (count x y)) := ((roster (widths x y)).symm r).1

def right (r : Fin (count x y)) :=
  ((groupIndex y (x (left x y r))).symm ((roster (widths x y)).symm r).2).val

theorem count_eq : count x y = ∑ u, ∑ v, if x u = y v then 1 else 0 := by
  unfold count widths groupSize
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => if_congr eq_comm rfl rfl

theorem sum_eq (f : Fin a → Fin b → ℤ) :
    (∑ r, f (left x y r) (right x y r)) = ∑ u, ∑ v, if x u = y v then f u v else 0 := by
  let F (z : FlatIdx (widths x y)) := f z.1 ((groupIndex y (x z.1)).symm z.2).val
  refine (Equiv.sum_comp (roster (widths x y)).symm F).trans ?_
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro u _
  refine (Equiv.sum_comp (groupIndex y (x u)).symm (fun v => f u v.val)).trans ?_
  have hs : (∑ v ∈ univ.filter (fun v => y v = x u), f u v) =
      ∑ v : {v // y v = x u}, f u v.val := sum_subtype _ (by simp) _
  rw [← hs, sum_filter]
  exact sum_congr rfl fun v _ => if_congr eq_comm rfl rfl

theorem hist_eq (key : Fin a → Fin b → ℕ) (wt : Fin a → Fin b → ℤ) :
    Val.hist (fun r => key (left x y r) (right x y r)) (fun r => wt (left x y r) (right x y r)) =
      .arr fun k => .num (∑ u, ∑ v, if x u = y v ∧ key u v = k then wt u v else 0) := by
  unfold Val.hist
  congr 1
  funext k
  congr 1
  simpa only [ite_and] using sum_eq x y (fun u v => if key u v = k then wt u v else 0)

end Join

open Join

theorem join_ok {I : Type} {n a b : I → ℕ} {e : I → Val}
    (x : ∀ i, Fin (a i) → ℕ) (y : ∀ i, Fin (b i) → ℕ)
    (key : ∀ i, Fin (a i) → Fin (b i) → ℕ) (wt : ∀ i, Fin (a i) → Fin (b i) → ℤ)
    (fa : FastN n e a) (pa : Poly n a) (fb : FastN n e b) (pb : Poly n b)
    (fx : FastN (n ∘ Sigma.fst) (ext e a) (fun j => x j.1 j.2))
    (px : Poly (n ∘ Sigma.fst) (fun j : Idx a => x j.1 j.2))
    (fy : FastN (n ∘ Sigma.fst) (ext e b) (fun j => y j.1 j.2))
    (py : Poly (n ∘ Sigma.fst) (fun j : Idx b => y j.1 j.2))
    (fk : FastN (n ∘ Sigma.fst ∘ Sigma.fst) (ext (ext e a) (b ∘ Sigma.fst))
      (fun j => key j.1.1 j.1.2 j.2))
    (pk : Poly (n ∘ Sigma.fst ∘ Sigma.fst)
      (fun j : Idx (b ∘ (Sigma.fst : Idx a → I)) => key j.1.1 j.1.2 j.2))
    (fw : FastZ (n ∘ Sigma.fst ∘ Sigma.fst) (ext (ext e a) (b ∘ Sigma.fst))
      (fun j => wt j.1.1 j.1.2 j.2)) :
    Can n e (fun i => a i + b i + ∑ u, ∑ v, if x i u = y i v then 1 else 0)
      (fun i => .arr fun k => .num (∑ u, ∑ v,
        if x i u = y i v ∧ key i u v = k then wt i u v else 0)) := by
  obtain ⟨D,hd,hg⟩ := group_ok y fb pb fy py
  let A (i : I) := Val.pair (e i) (D i)
  let d (i : I) := widths (x i) (y i)
  let m (i : I) := Join.count (x i) (y i)
  have he : Fast n A e := Can.fst _ _
  have hD : Fast n A D := Can.snd _ _
  have fd : FastN (n ∘ Sigma.fst) (ext A a) (fun j => d j.1 j.2) :=
    hg.size Sigma.fst (Fast.extend hD a) (Fast.comp (idx_comp he) fx) px
  have pd : Poly (n ∘ Sigma.fst) (fun j : Idx a => d j.1 j.2) :=
    (pb.comp Sigma.fst).mono fun _ => groupSize_le ..
  have pm : Poly n m := flat_poly d pa pd
  obtain ⟨F,hf,hflat⟩ := flatten_ok d (Fast.comp he fa) pa fd pd
  let B (i : I) := Val.pair (A i) (F i)
  have hA : Fast n B A := Can.fst _ _
  have hF : Fast n B F := Can.snd _ _
  have fm : FastN n B m := Fast.comp hF hflat.size
  let p := (Sigma.fst : Idx m → I)
  let u (j : Idx m) := left (x j.1) (y j.1) j.2
  let v (j : Idx m) := right (x j.1) (y j.1) j.2
  let r (j : Idx m) : Idx a := ⟨p j,u j⟩
  let z (j : Idx m) : Idx (b ∘ (Sigma.fst : Idx a → I)) := ⟨r j,v j⟩
  have fu : FastN (n ∘ p) (ext B m) (fun j => (u j).val) :=
    hflat.first p (Fast.extend hF m) (fun j => j.2) FastN.idx
  have hr : Fast (n ∘ p) (ext B m) (ext e a ∘ r) :=
    Fast.pair (Fast.extend (Fast.comp hA he) m) fu
  have fv : FastN (n ∘ p) (ext B m) (fun j => (v j).val) :=
    hg.lookup p (Fast.extend (Fast.comp hA hD) m) (Fast.comp hr (Fast.pull fx r)) (px.comp r)
      (fun j => ((roster (d (p j))).symm j.2).2)
      (hflat.second p (Fast.extend hF m) (fun j => j.2) FastN.idx)
  have hz : Fast (n ∘ p) (ext B m) (ext (ext e a) (b ∘ Sigma.fst) ∘ z) := Fast.pair hr fv
  have h := Can.histFast pm fm
    (fun i j => key i (left (x i) (y i) j) (right (x i) (y i) j))
    (fun i j => wt i (left (x i) (y i) j) (right (x i) (y i) j)) (pk.comp z)
    (Fast.comp hz (Fast.pull (Fast.pair fk fw) z))
  refine ((((attach hd).comp (attach hf)).comp h).le ?_).congr ?_
  · intro i; change b i + a i + Join.count (x i) (y i) ≤ _
    rw [count_eq, add_comm (b i)]
  · intro i; exact hist_eq ..

#print axioms join_ok

end Boost.Offset
