/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.JoinPrefix

noncomputable section
open scoped Classical
namespace Boost.Offset
open Finset

namespace Join

def rankCode {a : ℕ} (x : Fin a → ℕ) (u : Fin a) := code (x u) (groupRank x u)

theorem rankCode_total {a : ℕ} (x : Fin a → ℕ) (k : ℕ) (r : Fin (groupSize x k)) :
    total (rankCode x) Fin.val (code k r.val) = ((groupIndex x k).symm r).val.val := by
  let v := (groupIndex x k).symm r
  have hv : groupIndex x k v = r := Equiv.apply_symm_apply ..
  have he : rankCode x v.val = code k r.val :=
    code_eq.mpr ⟨v.property, congrArg Fin.val hv⟩
  unfold total
  rw [sum_eq_single_of_mem v.val (mem_univ _), if_pos he]
  intro u _ hne
  apply if_neg
  intro h
  obtain ⟨hk,hr⟩ := code_eq.mp h
  have hu : groupIndex x k ⟨u,hk⟩ = r := Fin.ext hr
  exact hne (congrArg Subtype.val ((groupIndex x k).injective (hu.trans hv.symm)))

theorem attach {I : Type} {n a : I → ℕ} {e D : I → Val} (h : Can n e a D) :
    Can n e a (fun i => .pair (e i) (D i)) := (Can.pair .id h).le (by simp)

theorem both {I : Type} {n a : I → ℕ} {e D F : I → Val} (h : Can n e a D) (g : Can n e a F) :
    Can n e a (fun i => .pair (D i) (F i)) :=
  (Can.pair h g).mono (.add (.of_le fun _ => le_rfl) (.of_le fun _ => le_rfl))

theorem chain {I : Type} {n a : I → ℕ} {e D F : I → Val} (h : Can n e a D) (g : Can n D a F) :
    Can n e a F := (Can.comp h g).mono (.add (.of_le fun _ => le_rfl) (.of_le fun _ => le_rfl))

theorem idx_comp {I : Type} {n a : I → ℕ} {e D : I → Val} (h : Fast n e D) :
    Fast (n ∘ Sigma.fst) (ext e a) (ext D a) := Fast.pair (Fast.extend h a) FastN.idx

end Join

open Join

theorem group_ok {I : Type} {n a : I → ℕ} {e : I → Val} (x : ∀ i, Fin (a i) → ℕ)
    (fa : FastN n e a) (pa : Poly n a)
    (fx : FastN (n ∘ Sigma.fst) (ext e a) (fun j => x j.1 j.2))
    (px : Poly (n ∘ Sigma.fst) (fun j : Idx a => x j.1 j.2)) :
    ∃ D : I → Val, Can n e a D ∧ GroupOK n D x := by
  obtain ⟨c,hc⟩ := show Poly n a from pa
  let l (i : I) := Digits.cap (n i) c
  have fl : FastN n e l := Digits.cap_fast c
  have sl : Short n l := Digits.cap_short n c
  let tr (i : I) := tree (x i) Fin.val (fun _ => 1) (l i)
  have ht : Can n e a tr := tree_can x (fun _ => Fin.val) (fun _ _ => 1) fa pa fl sl
    fx px FastN.idx pa.index (.const 1)
  let A (i : I) := Val.pair (e i) (tr i)
  have ha : Can n e a A := attach ht
  have he : Fast n A e := Can.fst _ _
  have fr {J : Type} {env : J → Val} (p : J → I) (hd : Fast (n ∘ p) env (A ∘ p))
      (u : ∀ j, Fin (a (p j))) (fu : FastN (n ∘ p) env (fun j => (u j).val)) :
      FastN (n ∘ p) env (fun j => groupRank (x (p j)) (u j)) := by
    let r (j : J) : Idx a := ⟨p j,u j⟩
    have ho : Fast (n ∘ p) env (e ∘ p) := Fast.fst hd
    have fk : FastN (n ∘ p) env (fun j => x (p j) (u j)) :=
      Fast.comp (Fast.pair ho fu) (Fast.pull fx r)
    exact tree_get (a := a ∘ p) (x := fun j => x (p j)) (t := fun _ => Fin.val)
      (w := fun _ _ => 1) (Fast.snd hd) (Fast.comp ho (Fast.pull fl p)) (sl.comp p)
      fk (px.comp r) fu (fun j => (u j).isLt.trans (Digits.lt_cap_pow (hc (p j))))
  have fr' := fr (env := ext A a) (Sigma.fst : Idx a → I) (Can.fst _ _)
    (fun j => j.2) FastN.idx
  have pr : Poly (n ∘ Sigma.fst) (fun j : Idx a => groupRank (x j.1) j.2) :=
    (pa.comp Sigma.fst).mono fun j => (groupRank_lt _ _).le.trans (groupSize_le ..)
  have fx' := Fast.comp (idx_comp he) fx
  have hs := histN_can x (fun _ _ => 1) (Fast.comp he fa) pa fx' px (.const 1)
  have hi := histN_can (fun i => rankCode (x i)) (fun _ => Fin.val) (Fast.comp he fa) pa
    (code_fast fx' fr') (code_poly px pr) FastN.idx
  refine ⟨_,chain ha (attach (both hs hi)),?_⟩
  constructor
  · intro J env p hd k fk pk
    exact histN_get (a := a ∘ p) (x := fun j => x (p j)) (w := fun _ _ => 1)
      (Fast.fst (Fast.snd hd)) fk pk
  · intro J env p hd u fu
    exact fr p (Fast.fst hd) u fu
  · intro J env p hd k fk pk r fr
    have pr' : Poly (n ∘ p) (fun j => (r j).val) :=
      (pa.comp p).mono fun j => (r j).isLt.le.trans (groupSize_le ..)
    apply (histN_get (a := a ∘ p) (x := fun j => rankCode (x (p j))) (w := fun _ => Fin.val)
      (Fast.snd (Fast.snd hd)) (code_fast fk fr) (code_poly pk pr')).congr
    intro j
    exact congrArg Val.nat (rankCode_total ..)

theorem join_group : GroupBuild := @group_ok

#print axioms group_ok

end Boost.Offset
