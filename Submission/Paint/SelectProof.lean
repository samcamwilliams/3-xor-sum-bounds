/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Paint.Select

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Boost.Paint
open Joint Strip

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Selection

variable {p a c j : ℕ} [Fact p.Prime] {X Y : Type} [Fintype X] [Fintype Y]
  (D : Contest X Y p a c) (G : Rows p j (a+1)) (M : Menu p 1 (a+1))

theorem nonzero (x : Vec p (a+1)) (h : x (Fin.last a) = 1) : x ≠ 0 := by
  intro he
  rw [he, Pi.zero_apply] at h
  exact zero_ne_one h

omit [Fintype X] [Fintype Y] in
theorem independent (x : X) (hne : D.first x ≠ D.second x) :
    LinearIndependent (ZMod p) ![D.first x, D.second x] := by
  apply linearIndependent_fin2.mpr
  refine ⟨nonzero _ (D.two x), ?_⟩
  intro b hb
  change b • D.second x = D.first x at hb
  have he : b = 1 := by
    simpa only [Pi.smul_apply, smul_eq_mul, D.one, D.two, mul_one] using congrFun hb (Fin.last a)
  rw [he, one_smul] at hb
  exact hne hb.symm

theorem push_prefix (r : Fin M.len) (x : Vec p (a+1)) (y : Vec p c)
    (h : push (step G (M.row r)) x = front (j+1) y) : push G x = front j y := by
  funext i
  simpa only [push, step, Fin.snoc_castSucc, front, Fin.val_castSucc] using congrFun h i.castSucc

omit [Fintype X] [Fintype Y] in
theorem event (x : X) :
    p^2 * (∑ r, if D.valid (step G (M.row r)) x then 1 else 0) ≤
      2 * M.len * (if D.valid G x then 1 else 0) +
      2 * p * M.len * (if D.valid G x ∧ D.first x = D.second x then 1 else 0) := by
  by_cases h : D.valid G x
  · rw [if_pos h]
    by_cases he : D.first x = D.second x
    · rw [if_pos ⟨h,he⟩]
      have hs := Shear.event M G (D.first x) (D.goal x) (nonzero _ (D.one x)) 1
      rw [if_pos h.1] at hs
      rw [sq, mul_assoc]
      refine le_trans (Nat.mul_le_mul_left p (le_trans (Nat.mul_le_mul_left p ?_) hs)) ?_
      · exact sum_le_sum fun r _ => by
          by_cases hv : D.valid (step G (M.row r)) x
          · rw [if_pos hv, if_pos hv.1]
          · rw [if_neg hv]; exact Nat.zero_le _
      · exact (show p * (2 * M.len * 1) = 2 * p * M.len * 1 by ring).le.trans (Nat.le_add_left _ _)
    · refine le_trans ?_ (Nat.le_add_right _ _)
      rw [mul_one, sum_boole, Nat.cast_id]
      have hh := M.even 2 (by decide) _ (independent D x he)
        ![front (j+1) (D.goal x) (Fin.last j), front (j+1) (D.want x) (Fin.last j)]
      refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) hh
      intro r hr
      have hv := (mem_filter.mp hr).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro i
      fin_cases i
      · simpa only [push, step, Fin.snoc_last] using! congrFun hv.1 (Fin.last j)
      · simpa only [push, step, Fin.snoc_last] using! congrFun hv.2 (Fin.last j)
  · have miss (r : Fin M.len) : ¬D.valid (step G (M.row r)) x := fun hv =>
      h ⟨push_prefix G M r _ _ hv.1, push_prefix G M r _ _ hv.2⟩
    simp [miss]

omit [Fintype Y] in
theorem pair_sum : p^2 * (∑ r, D.pairs (step G (M.row r))) ≤
    2 * M.len * D.pairs G + 2 * p * M.len * D.same G := by
  simp only [Contest.pairs, Contest.same, Fintype.card_subtype, card_filter]
  rw [sum_comm, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun x _ => event D G M x

omit [Fintype X] in
theorem single_sum : p * (∑ r, D.singles (step G (M.row r))) ≤ 2 * M.len * D.singles G := by
  unfold Contest.singles assess
  rw [sum_comm, mul_sum, mul_sum]
  exact sum_le_sum fun y _ => Shear.event M G _ _ (nonzero _ (D.last y)) 1

theorem score_step {B W L U V P S T : ℕ} (hj : j < c) (hs : p^j * S ≤ B)
    (hu : p^2 * U ≤ 2 * L * P + 2 * p * L * S) (hv : p * V ≤ 2 * L * T) :
    p^2 * (p^c * U + L * (p^(2*(c-(j+1))) * B) + p^(2*c-(j+1)) * W * V) ≤
      L * (4 * (p^c * P + p^(2*(c-j)) * B + p^(2*c-j) * W * T)) := by
  have hb : p^2 * p^(2*(c-(j+1))) = p^(2*(c-j)) := by
    rw [← pow_add, show 2+2*(c-(j+1)) = 2*(c-j) by omega]
  have hw : p * p^(2*c-(j+1)) = p^(2*c-j) := by
    rw [← pow_succ', show 2*c-(j+1)+1 = 2*c-j by omega]
  have he : p^c * p * S ≤ p^(2*(c-j)) * B := by
    calc
      _ = p^(c+1-j) * (p^j * S) := by
        rw [← mul_assoc, ← pow_add, show c+1-j+j = c+1 by omega, pow_succ]
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)) hs
  calc
    _ = p^c * (p^2 * U) + L * (p^(2*(c-j)) * B) + p^(2*c-j) * W * (p * V) := by
      rw [← hb, ← hw]; ring
    _ ≤ p^c * (2 * L * P + 2 * p * L * S) + L * (p^(2*(c-j)) * B) +
        p^(2*c-j) * W * (2 * L * T) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hu) le_rfl) (Nat.mul_le_mul_left _ hv)
    _ = 2 * L * (p^c * p * S) + L * (2 * p^c * P + p^(2*(c-j)) * B + 2 * p^(2*c-j) * W * T) := by ring
    _ ≤ 2 * L * (p^(2*(c-j)) * B) + L * (2 * p^c * P + p^(2*(c-j)) * B + 2 * p^(2*c-j) * W * T) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ he) le_rfl
    _ ≤ _ := by
      refine le_trans (Nat.le_add_right _
        (L * (2 * p^c * P + p^(2*(c-j)) * B + 2 * p^(2*c-j) * W * T))) ?_
      exact le_of_eq (by ring)

variable (B W : ℕ)

def good (r : Fin M.len) := p^2 * D.score (step G (M.row r)) B W ≤ 4 * D.score G B W

theorem exists_good (hj : j < c) (hs : p^j * D.same G ≤ B) : ∃ r, good D G M B W r := by
  have h : (∑ r, p^2 * D.score (step G (M.row r)) B W) ≤
      ∑ _r : Fin M.len, 4 * D.score G B W := by
    unfold Contest.score
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, sum_const,
      smul_eq_mul, smul_eq_mul, card_univ, Fintype.card_fin, ← mul_sum, ← mul_sum]
    exact score_step hj hs (pair_sum D G M) (single_sum D G M)
  obtain ⟨r,_,hr⟩ := exists_le_of_sum_le ⟨⟨0,M.pos⟩, mem_univ _⟩ h
  exact ⟨r,hr⟩

theorem bound : D.score G B W ≤ p^c * (Fintype.card X + p^c * B + p^c * W * Fintype.card Y) := by
  have hp : D.pairs G ≤ Fintype.card X := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have ht : D.singles G ≤ Fintype.card Y := by
    simpa [Contest.singles] using Shear.bound (fun _ : Y => 1) D.right D.need G
  have hpos := (Fact.out : p.Prime).pos
  calc
    _ ≤ p^c * Fintype.card X + p^(2*c)*B + p^(2*c)*W*Fintype.card Y :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hp)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hpos (by omega))))
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hpos (by omega))) ht)
    _ = _ := by rw [two_mul, pow_add]; ring

def advance : Rows p (j+1) (a+1) :=
  step G (M.row (Search.select M.pos (good D G M B W)))

def rows : (j : ℕ) → Rows p j (a+1)
  | 0 => Fin.elim0
  | j+1 => advance D (rows j) M B W

theorem rows_spec (hs : ∀ j (G : Rows p j (a+1)), j ≤ c → p^j * D.same G ≤ B) :
    p^(2*c) * (D.pairs (rows D M B W c) + W * D.singles (rows D M B W c)) ≤
      4^c * (Fintype.card X + p^c * B + p^c * W * Fintype.card Y) := by
  let R := rows D M B W
  let A := Fintype.card X + p^c * B + p^c * W * Fintype.card Y
  have estimate (k : ℕ) (hk : k ≤ c) : (p^2)^k * D.score (R k) B W ≤ 4^k * (p^c * A) := by
    induction k with
    | zero => simpa only [pow_zero, one_mul] using bound D (R 0) B W
    | succ k ih =>
      have step_le : p^2 * D.score (R (k+1)) B W ≤ 4 * D.score (R k) B W :=
        Search.select_spec M.pos (f := good D (R k) M B W)
          (exists_good D (R k) M B W hk (hs k _ (Nat.le_of_succ_le hk)))
      calc
        _ = (p^2)^k * (p^2 * D.score (R (k+1)) B W) := by rw [pow_succ, mul_assoc]
        _ ≤ (p^2)^k * (4 * D.score (R k) B W) := Nat.mul_le_mul_left _ step_le
        _ = 4 * ((p^2)^k * D.score (R k) B W) := mul_left_comm ..
        _ ≤ 4 * (4^k * (p^c * A)) := Nat.mul_le_mul_left _ (ih (Nat.le_of_succ_le hk))
        _ = _ := by rw [pow_succ', mul_assoc]
  have finish : p^c * (D.pairs (R c) + W * D.singles (R c)) ≤ D.score (R c) B W := by
    unfold Contest.score
    rw [show 2*c-c = c by omega, mul_add, ← mul_assoc]
    exact Nat.add_le_add (Nat.le_add_right _ _) le_rfl
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Fact.out : p.Prime).pos c)
  rw [mul_left_comm, mul_left_comm (p^c) (4^c), pow_mul]
  exact le_trans (Nat.mul_le_mul_left _ finish) (estimate c le_rfl)

end Selection

theorem select_goal : SelectGoal := by
  intro p inst I n d c time B W e X Y fintX fintY D sd fd sc fc ht px py pw pb hs score
  obtain ⟨M,ok⟩ := menu_exists p 1
  let dim := fun i => d i + 1
  have sdim : Short n dim := sd.add (Short.const 1)
  have fdim : FastN n e dim := fd.add (FastN.const 1)
  have pc := sc.pow p
  have ps := pc.mul ((px.add (pc.mul pb)).add ((pc.mul pw).mul py))
  let R := fun i => Selection.rows (D i) (M (dim i)) (B i) (W i)
  refine ⟨fun i => R i (c i), ?_, fun i => Selection.rows_spec _ _ _ _ (hs i)⟩
  let state := fun i j => matrix (R i j)
  have init : Fast n e (fun i => state i 0) := Search.empty_matrix (fun i => R i 0)
  let u := (Sigma.fst : Idx c → I)
  let env := fun z : Idx c => (ext e c z).pair (state z.1 z.2.val)
  let idx := fun z : Idx c => z.2.val
  let G := fun z : Idx c => R z.1 (idx z)
  have hx : Fast (n ∘ u) env (ext e c) := Can.fst _ _
  have he : Fast (n ∘ u) env (e ∘ u) := Fast.fst hx
  have hg : MatrixOK (n ∘ u) (dim ∘ u) env idx G := ⟨sc.index, Fast.snd hx, Can.snd _ _⟩
  have fd' : FastN (n ∘ u) env (dim ∘ u) := Fast.comp hx (Fast.extend fdim c)
  let len := fun z : Idx c => (M (dim z.1)).len
  let f := fun z : Idx c => Selection.good (D z.1) (G z) (M (dim z.1)) (B z.1) (W z.1)
  let pick := fun z : Idx c => Search.select (M (dim z.1)).pos (f z)
  obtain ⟨sl,fl,_⟩ := ok (sdim.slow.comp u) fd'
  have hpick : Can (n ∘ u) env (time ∘ u) (fun z => .nat (pick z).val) := by
    apply Search.select_can f (fun z => (M (dim z.1)).pos) fl sl (fun z => ht z.1)
    let v := (Sigma.fst : Idx len → Idx c)
    have hy : Fast (n ∘ u ∘ v) (ext env len) (env ∘ v) := Can.fst _ _
    have he' := Fast.extend he len
    have hg' := hg.pull v hy
    have row := Search.menu_row ok ((sdim.slow.comp u).comp v) (Fast.extend fd' len)
      (fun z => z.2) (FastN.idx (n := n ∘ u))
    have hg'' := Search.append_row (fun z : Idx len => G z.1)
      (fun z => (M (dim z.1.1)).row z.2) hg' row
    have hnew := score (u ∘ v) _ he' hg'' (fun z => z.1.2.isLt)
    have hold := score (u ∘ v) _ he' hg' (fun z => z.1.2.isLt.le)
    refine Search.scaled (p^2) 4 ?_ ?_ hnew hold
    · exact (ps.comp (u ∘ v)).mono fun _ => Selection.bound _ _ _ _
    · exact (ps.comp (u ∘ v)).mono fun _ => Selection.bound _ _ _ _
  have body : Can (n ∘ u) env (time ∘ u) (fun z => state z.1 (idx z+1)) := by
    apply Search.post (Search.join (Fast.any Can.id _) hpick)
    let env' := fun z => (env z).pair (.nat (pick z).val)
    have hy : Fast (n ∘ u) env' env := Can.fst _ _
    have hg' : MatrixOK (n ∘ u) (dim ∘ u) env' idx G := hg.pull id hy
    have row := Search.menu_row ok (sdim.slow.comp u) (Fast.comp hy fd') pick (Can.snd _ _)
    exact (Search.append_row G _ hg' row).fast
  exact (Can.iterBound (b := time) sc.poly fc state init ht body).mono (Within.mul sc.slow)

end Boost.Paint

#print axioms Boost.Paint.select_goal
