/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Board

noncomputable section
open scoped Classical
namespace Boost.Shell
open Joint Offset Finset
open Mid (Bits)

variable {G E C : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup C]
  {f d h t o J s : ℕ} (B : Board G E f d h t o)

private theorem partner_of_same (u v : Point G E) (hv : (B.loc v).1 = (B.loc u).1) :
    B.partner ((B.loc v).2 - (B.loc u).2) u = v := by
  unfold Board.partner Board.word
  rw [← B.rotor.add, sub_add_cancel, ← hv]
  exact B.pt_word v

private theorem mark_of_same (u v : Point G E) (hv : (B.loc v).1 = (B.loc u).1) :
    B.mark ((B.loc v).2 - (B.loc u).2) (B.word u) := by
  refine ⟨by rw [B.pt_word], ?_⟩
  change B.loc (B.partner _ u) = _
  rw [partner_of_same B u v hv, B.pt_word, sub_add_cancel, ← hv]

private theorem loc_of_mark (u : Point G E) (a : Septs h) (ha : B.mark a (B.word u)) :
    B.loc (B.partner a u) = ((B.loc u).1, a + (B.loc u).2) := by
  simpa only [Board.partner, B.pt_word] using ha.2

private def shiftAt (u v : Trip G E s) : Wrd (Septs h) s :=
  fun j => (B.loc (v j)).2 - (B.loc (u j)).2

private def sameRep (u v : Trip G E s) : Prop :=
  ∀ j, (B.loc (v j)).1 = (B.loc (u j)).1

variable (L : Flag h J) (b : ℕ)

private theorem slot_kernel (u v : Trip G E s) (z : ℤ) :
    (∑ r : Wrd (Fin (J+1)) s, coef (b*s) r *
      (if ∀ j, B.atSlot L (r j) (v j) = B.atSlot L (r j) (u j) then z else 0)) =
    if sameRep B u v then boxFun L.C (b*s) (shiftAt B u v) * z else 0 := by
  by_cases hv : sameRep B u v
  · rw [if_pos hv, boxFun, sum_mul]
    apply sum_congr rfl
    intro r _
    have he : (∀ j, B.atSlot L (r j) (v j) = B.atSlot L (r j) (u j)) ↔
        ∀ j, shiftAt B u v j ∈ L.C (r j) := by
      simp only [Board.atSlot, Prod.mk.injEq, L.eq, shiftAt, show ∀ j,
        (B.loc (v j)).1 = (B.loc (u j)).1 from hv, true_and]
    by_cases hm : ∀ j, shiftAt B u v j ∈ L.C (r j)
    · rw [if_pos (he.mpr hm)]
      simp [hm]
    · rw [if_neg (mt he.mp hm)]
      obtain ⟨j, hj⟩ := not_forall.mp hm
      rw [prod_eq_zero (mem_univ j) (if_neg hj), mul_zero, zero_mul]
  · rw [if_neg hv]
    apply sum_eq_zero
    intro r _
    rw [if_neg (fun he => hv (fun j => (Prod.mk.inj (he j)).1)), mul_zero]

variable [Fintype G] [Fintype E] (D : Jobs G E C s) (S : Trip G E s →+ Wrd C s)

private def contribution (u : Trip G E s) (a : Wrd (Septs h) s) : ℤ :=
  if ∀ j, B.mark (a j) (B.word (u j)) then
    boxFun L.C (b*s) a * ∑ w, term D S u (fun j => B.partner (a j) (u j)) w else 0

private theorem full_expand (u : Trip G E s) :
    full B D S L b u = ∑ a, contribution B L b D S u a := by
  unfold full box contribution
  conv_lhs => simp only [mul_sum]
  rw [sum_comm]
  simp_rw [slot_kernel B L b]
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun v _ => shiftAt B u v) (fun a _ j => B.partner (a j) (u j))
    ?_ ?_ ?_ ?_ ?_
  · intro v hv
    exact mem_filter.mpr ⟨mem_univ _, fun j => mark_of_same B _ _ ((mem_filter.mp hv).2 j)⟩
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩
    rw [loc_of_mark B _ _ ((mem_filter.mp ha).2 j)]
  · intro v hv
    exact funext fun j => partner_of_same B _ _ ((mem_filter.mp hv).2 j)
  · intro a ha
    funext j
    simp only [shiftAt, loc_of_mark B _ _ ((mem_filter.mp ha).2 j), add_sub_cancel_right]
  · intro v hv
    have he : (fun j => B.partner (shiftAt B u v j) (u j)) = v :=
      funext fun j => partner_of_same B _ _ ((mem_filter.mp hv).2 j)
    rw [he]

private theorem full_sub_corr (u : Trip G E s) :
    full B D S L b u - corr B D S L b u = ∑ w, term D S u u w := by
  let F := contribution B L b D S u
  have hc : corr B D S L b u = ∑ a ∈ univ.erase 0, F a := by
    calc
      _ = ∑ a ∈ univ.filter (live L b), F a :=
        (sum_subtype _ (p := live L b) (by simp) F).symm
      _ = _ := by
        apply sum_subset
        · intro a ha
          exact mem_erase.mpr ⟨(mem_filter.mp ha).2.1, mem_univ _⟩
        intro a ha hn
        have hz : boxFun L.C (b*s) a = 0 := by
          by_contra hne
          exact hn (mem_filter.mpr ⟨mem_univ _, (mem_erase.mp ha).1, hne⟩)
        simp [F, contribution, hz]
  have hm (j : Fin s) : B.mark 0 (B.word (u j)) := by
    simp [Board.mark, B.rotor.zero]
  have hz : boxFun L.C (b*s) (0 : Wrd (Septs h) s) = 1 :=
    boxFun_zero L.zero L.mono L.last _ _
  rw [full_expand, hc, ← sum_erase_add univ F (mem_univ 0), add_sub_cancel_left]
  simp only [F, contribution, Pi.zero_apply, hm, implies_true, if_true, hz, one_mul,
    Board.partner, B.rotor.zero, B.pt_word]

theorem recover {I G E C : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup C]
    [Fintype G] [Fintype E] [Fintype C] {s n : I → ℕ} {e : I → Val}
    {D : ∀ i, Jobs G E C (s i)} (hd : JobsOK n e D) (i : I) {f d h t o J : ℕ}
    (B : Board G E f d h t o) (S : Trip G E (s i) →+ Wrd C (s i)) (L : Flag h J)
    (b : ℕ) (x y : Wrd G (s i)) (z : Wrd E (s i)) :
    full B (D i) S L b (trip x y z) - corr B (D i) S L b (trip x y z) =
      (D i z).count x y := by
  rw [full_sub_corr, Job.count]
  apply Fintype.sum_equiv (Equiv.addLeft z)
  intro w
  rw [hd.left i z, hd.right i z, hd.wleft i z, hd.wright i z]
  simp only [term, equal, weight, target, show (Equiv.addLeft z) w = z + w from rfl,
    add_sub_cancel_left, add_left_inj]
  rfl

end Boost.Shell
