/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.IsolateDefs
import Submission.Boost.Prune
import Submission.Boost.Search

noncomputable section
open scoped Classical
open Finset
namespace Boost.Offset.Isolation

private theorem bad_bound {N : ℕ} (hN : 0 < N) (f : Fin N → ℕ) (B : ℕ)
    (hf : ∑ a, f a ≤ 2*N*B) : 3*(univ.filter fun a => 8*B < f a).card < N := by
  let S := univ.filter fun a => 8*B < f a
  change 3*S.card < N
  by_contra! h
  have hn : S.Nonempty := card_pos.mp (by omega)
  have hlt : (∑ _ ∈ S, 8*B) < ∑ a ∈ S, f a := by
    apply sum_lt_sum_of_nonempty hn
    exact fun _ ha => (mem_filter.mp ha).2
  have hle := hlt.trans_le ((sum_le_sum_of_subset (subset_univ S)).trans hf)
  rw [sum_const,smul_eq_mul,← mul_assoc] at hle
  exact (not_lt_of_ge (Nat.mul_le_mul_right B (show 2*N ≤ S.card*8 by omega))) hle

private theorem triple {N : ℕ} (hN : 0 < N) (f g h : Fin N → ℕ) (A B C : ℕ)
    (hf : ∑ a, f a ≤ 2*N*A) (hg : ∑ a, g a ≤ 2*N*B) (hh : ∑ a, h a ≤ 2*N*C) :
    ∃ a, f a ≤ 8*A ∧ g a ≤ 8*B ∧ h a ≤ 8*C := by
  let S := univ.filter fun a => 8*A < f a
  let T := univ.filter fun a => 8*B < g a
  let U := univ.filter fun a => 8*C < h a
  have hs : 3*S.card < N := bad_bound hN f A hf
  have ht : 3*T.card < N := bad_bound hN g B hg
  have hu : 3*U.card < N := bad_bound hN h C hh
  have hl : (S ∪ T ∪ U).card < (univ : Finset (Fin N)).card := by
    rw [card_univ,Fintype.card_fin]
    have := card_union_le S T
    exact (card_union_le _ _).trans_lt (by omega)
  obtain ⟨a,_,hout⟩ := exists_mem_notMem_of_card_lt_card hl
  exact ⟨a,by simpa [S,T,U,not_or,and_assoc] using hout⟩

section
variable {p n d j g : ℕ} [Fact p.Prime]

def test (T : Trial n d) (G : Rows p j d) (M : Menu p 1 d) (a : Fin M.len) : Prop :=
  p * (clashes (step G (M.row a)) T.Ls T.L).card ≤ 8 * (clashes G T.Ls T.L).card ∧
  p * (clashes (step G (M.row a)) T.Rs T.R).card ≤ 8 * (clashes G T.Rs T.R).card ∧
  p * (clashes (step G (M.row a)) T.Us T.U).card ≤ 8 * (clashes G T.Us T.U).card

def nextRows (T : Trial n d) (G : Rows p j d) (M : Menu p 1 d) : Rows p (j+1) d :=
  step G (M.row (Search.select M.pos (test T G M)))

def rows (T : Trial n d) (M : Menu p 1 d) : (j : ℕ) → Rows p j d
  | 0 => Fin.elim0
  | j+1 => nextRows T (rows T M j) M

theorem shrink (T : Trial n d) (M : Menu p 1 d) (hp : 2*g < p) (ht : Regular T p g)
    (k b : ℕ) (h : n * 8^k * b ≤ p^k) :
    (clashes (rows T M k) T.Ls T.L).card * b ≤ T.Ls.card ∧
    (clashes (rows T M k) T.Rs T.R).card * b ≤ T.Rs.card ∧
    (clashes (rows T M k) T.Us T.U).card * b ≤ T.Us.card := by
  have ok (j : ℕ) : test T (rows T M j) M (Search.select M.pos (test T (rows T M j) M)) := by
    apply Search.select_spec
    have hl := Paired.clashes_sum_le (rows T M j) M T.Ls T.L Nat.one_pos ht.1.1 hp
    have hr := Paired.clashes_sum_le (rows T M j) M T.Rs T.R Nat.one_pos ht.1.2 hp
    have hu := Paired.clashes_sum_le (rows T M j) M T.Us T.U Nat.one_pos ht.2.2.2.2.1 hp
    rw [mul_sum] at hl hr hu
    exact triple M.pos _ _ _ _ _ _ hl hr hu
  have side (S : Finset (Fin n)) (V : Fin n → Fin d → ℤ)
      (hs : ∀ j, p * (clashes (rows T M (j+1)) S V).card ≤ 8 * (clashes (rows T M j) S V).card) :
      (clashes (rows T M k) S V).card * b ≤ S.card := by
    have hi : (clashes (rows T M 0) S V).card ≤ n*S.card := by
      apply (card_filter_le _ _).trans
      rw [card_product]
      exact Nat.mul_le_mul_right _ (by simpa using card_le_univ S)
    have hgeo := Search.geometric p 8 _ (fun j => (clashes (rows T M j) S V).card) hi hs k
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Fact.out : p.Prime).pos : 0 < p^k)
    rw [← mul_assoc]
    apply (Nat.mul_le_mul_right b hgeo).trans
    calc
      _ = n * 8^k * b * S.card := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ h
  exact ⟨side T.Ls T.L (fun j => (ok j).1), side T.Rs T.R (fun j => (ok j).2.1),
    side T.Us T.U (fun j => (ok j).2.2)⟩
end

open Search
variable {p : ℕ} [Fact p.Prime] {M : ∀ d, Menu p 1 d}
  {I : Type} {n d j k : I → ℕ} {e : I → Val}

theorem test_can (T : ∀ i, Trial (n i) (d i)) (G : ∀ i, Rows p (j i) (d i))
    (a : ∀ i, Fin (M (d i)).len) (ht : Ready n d e T) (hg : MatrixOK n d e j G)
    (hg' : MatrixOK n d e (fun i => j i+1) (fun i => step (G i) ((M (d i)).row (a i)))) :
    Can n e n (fun i => bit (test (T i) (G i) (M (d i)) (a i))) := by
  let G' := fun i => step (G i) ((M (d i)).row (a i))
  have side {S : ∀ i, Finset (Fin (n i))} {V : ∀ i, Fin (n i) → Fin (d i) → ℤ}
      {w : ∀ i, Fin (n i) → ℤ} (hf : Feed n d e S V w) :
      Can n e n (fun i => bit (p * (clashes (G' i) (S i) (V i)).card ≤
        8 * (clashes (G i) (S i) (V i)).card)) := by
    refine scaled p 8 ?_ ?_ (Prune.side_count hf ht.short ht.width hg')
      (Prune.side_count hf ht.short ht.width hg)
    · exact ((Poly.self n).pow 2).mono fun i => by simpa [sq] using card_le_univ (clashes (G' i) (S i) (V i))
    · exact ((Poly.self n).pow 2).mono fun i => by simpa [sq] using card_le_univ (clashes (G i) (S i) (V i))
  exact both (side ht.left) (both (side ht.right) (side ht.target))

theorem next_can (ok : MenuOK p 1 M) (T : ∀ i, Trial (n i) (d i)) (G : ∀ i, Rows p (j i) (d i))
    (ht : Ready n d e T) (hg : MatrixOK n d e j G) :
    Can n e (fun i => n i + 1) (fun i => matrix (nextRows (T i) (G i) (M (d i)))) := by
  let len := fun i => (M (d i)).len
  let f := fun i => test (T i) (G i) (M (d i))
  let idx := fun i => Search.select (M (d i)).pos (f i)
  obtain ⟨sl,fl,_⟩ := ok ht.short.slow ht.width
  have hidx : Can n e (fun i => n i + 1) (fun i => .nat (idx i).val) := by
    apply select_can f (fun i => (M (d i)).pos) fl sl (fun _ => Nat.succ_pos _)
    have hx : Fast (n ∘ Sigma.fst) (ext e len) (e ∘ Sigma.fst) := Can.fst _ _
    have ht' := ht.pull Sigma.fst hx
    have hg' := hg.pull Sigma.fst hx
    have hr := menu_row ok ht'.short.slow ht'.width (fun z => z.2) FastN.idx
    have hg'' := append_row (fun z : Idx len => G z.1) (fun z => (M (d z.1)).row z.2) hg' hr
    exact (Isolation.test_can (M := M) (I := Idx len) (n := n ∘ Sigma.fst) (d := d ∘ Sigma.fst)
      (j := j ∘ Sigma.fst) (e := ext e len) (fun z => T z.1) (fun z => G z.1) (fun z => z.2)
      ht' hg' hg'').le (fun _ => Nat.le_succ _)
  apply post (join (Fast.any Can.id _) hidx)
  let env := fun i => (e i).pair (.nat (idx i).val)
  have hx : Fast n env e := Can.fst _ _
  have hg' : MatrixOK n d env j G := hg.pull id hx
  have hr := menu_row ok ht.short.slow (Fast.comp hx ht.width) idx (Can.snd _ _)
  exact (append_row G _ hg' hr).fast

theorem rows_can (ok : MenuOK p 1 M) (T : ∀ i, Trial (n i) (d i))
    (ht : Ready n d e T) (sk : Short n k) (fk : FastN n e k) :
    Can n e n (fun i => matrix (rows (T i) (M (d i)) (k i))) := by
  let state := fun i j => matrix (rows (T i) (M (d i)) j)
  have init : Fast n e (fun i => state i 0) := empty_matrix (fun i => rows (T i) (M (d i)) 0)
  let env := fun z : Idx k => (ext e k z).pair (state z.1 z.2.val)
  let idx := fun z : Idx k => z.2.val
  let G := fun z : Idx k => rows (T z.1) (M (d z.1)) z.2.val
  have hx : Fast (n ∘ Sigma.fst) env (ext e k) := Can.fst _ _
  have ht' := ht.pull Sigma.fst (Fast.fst hx)
  have hg : MatrixOK (n ∘ Sigma.fst) (d ∘ Sigma.fst) env idx G :=
    ⟨sk.index,Fast.snd hx,Can.snd _ _⟩
  have body : Can (n ∘ Sigma.fst) env ((fun i => n i + 1) ∘ Sigma.fst)
      (fun z => state z.1 (z.2.val+1)) := next_can ok (fun z : Idx k => T z.1) G ht' hg
  exact ((Can.iterBound (b := fun i => n i + 1) sk.poly fk state init
    (fun _ => Nat.succ_pos _) body).mono (Within.mul sk.slow)).mono ⟨0, fun i => by simp⟩

end Boost.Offset.Isolation
