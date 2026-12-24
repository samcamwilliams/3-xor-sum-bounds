/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.PaContract
import Submission.Offset.PaScore
import Submission.Boost.SearchRows

noncomputable section
open scoped Classical
namespace Boost.Offset.PaSearch

variable {p g m u w c : ℕ} [Fact p.Prime]

section
variable {n d j s : ℕ} (T : Trial n d) (H : Rows p ((u+w)*s) d)

def good (G : Rows p j d) (M : Menu p m d) (a : Fin M.len) : Prop :=
  p^m * potential T H (step G (M.row a)) m ≤ 2*p*potential T H G m

def advance (G : Rows p j d) (M : Menu p m d) : Rows p (j+1) d :=
  step G (M.row (Search.select M.pos (good T H G M)))

def rows (M : Menu p m d) : (j : ℕ) → Rows p j d
  | 0 => Fin.elim0
  | j+1 => advance T H (rows M j) M

theorem rows_spec (M : Menu p m d) (hdet : (2*m).factorial*g^(2*m) < p)
    (hb : T.Bounded g) (hu : Unique T H)
    (hs : (2*p)^(c*s)*(n*p^(u*s)*(p^(w*s))^m*d^(2*m)*((2*m).factorial*g^(2*m))^2)
      < (p^m)^(c*s)) : potential T H (rows T H M (c*s)) m = 0 := by
  have h (j : ℕ) : p^m * potential T H (rows T H M (j+1)) m ≤
      2*p*potential T H (rows T H M j) m :=
    Search.select_spec M.pos (f := good T H (rows T H M j) M)
      (exists_good_step T H _ M hb hdet)
  have hbound := Search.geometric (p^m) (2*p) _ (fun j => potential T H (rows T H M j) m)
    (potential_initial T H _ m g hb hu) h (c*s)
  by_contra hn
  exact (hbound.trans_lt hs).not_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn))

end

variable {I : Type} {n d j s t : I → ℕ} {e : I → Val}
  {P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop} {M : ∀ d, Menu p m d}

theorem advance_can (ok : MenuOK p m M) (h : BatchOK p g u w c P)
    (T : ∀ i, Trial (n i) (d i)) (H : ∀ i, Rows p ((u+w)*s i) (d i))
    (G : ∀ i, Rows p (j i) (d i))
    (ht : Ready n d e T) (hh : MatrixOK n d e (fun i => (u+w)*s i) H) (hg : MatrixOK n d e j G)
    (ss : Short n s) (fs : FastN n e s) (hj : ∀ i, j i < c*s i) (htime : ∀ i, 0 < t i)
    (hp : ∀ i, P (n i) (d i) ((u+w)*s i) (s i) (t i))
    (hr : ∀ i, Regular (T i) p g) (hu : ∀ i, Unique (T i) (H i)) :
    Can n e t (fun i => matrix (advance (T i) (H i) (G i) (M (d i)))) := by
  let len := fun i => (M (d i)).len
  let f := fun i => good (T i) (H i) (G i) (M (d i))
  let idx := fun i => Search.select (M (d i)).pos (f i)
  obtain ⟨sl,fl,_⟩ := ok ht.short.slow ht.width
  have hidx : Can n e t (fun i => .nat (idx i).val) := by
    apply Search.select_can f (fun i => (M (d i)).pos) fl sl htime
    have hx : Fast (n ∘ Sigma.fst) (ext e len) (e ∘ Sigma.fst) := Can.fst _ _
    have ht' := ht.pull Sigma.fst hx
    have hh' := hh.pull Sigma.fst hx
    have hg' := hg.pull Sigma.fst hx
    have fs' := Fast.extend fs len
    have row := Search.menu_row ok ht'.short.slow ht'.width (fun z => z.2) FastN.idx
    have hg'' := Search.append_row (fun z : Idx len => G z.1) (fun z => (M (d z.1)).row z.2) hg' row
    obtain ⟨px,hx'⟩ := score_ok (s := s ∘ Sigma.fst) (t := t ∘ Sigma.fst) m h
      (fun z => T z.1) (fun z => H z.1) _ ht' hh' hg'' (ss.comp Sigma.fst) fs'
      (fun z => hj z.1) (fun z => hp z.1) (fun z => hr z.1) (fun z => hu z.1)
    obtain ⟨py,hy'⟩ := score_ok (s := s ∘ Sigma.fst) (t := t ∘ Sigma.fst) m h
      (fun z => T z.1) (fun z => H z.1) _ ht' hh' hg' (ss.comp Sigma.fst) fs'
      (fun z => (hj z.1).le) (fun z => hp z.1) (fun z => hr z.1) (fun z => hu z.1)
    exact Search.scaled (p^m) (2*p) px py hx' hy'
  apply Search.post (Search.join (Fast.any Can.id _) hidx)
  let env := fun i => (e i).pair (.nat (idx i).val)
  have hx : Fast n env e := Can.fst _ _
  have hg' : MatrixOK n d env j G := hg.pull id hx
  have row := Search.menu_row ok ht.short.slow (Fast.comp hx ht.width) idx (Can.snd _ _)
  exact (Search.append_row G _ hg' row).fast

theorem rows_can (ok : MenuOK p m M) (h : BatchOK p g u w c P)
    (T : ∀ i, Trial (n i) (d i)) (H : ∀ i, Rows p ((u+w)*s i) (d i))
    (ht : Ready n d e T) (hh : MatrixOK n d e (fun i => (u+w)*s i) H)
    (ss : Short n s) (fs : FastN n e s) (htime : ∀ i, 0 < t i)
    (hp : ∀ i, P (n i) (d i) ((u+w)*s i) (s i) (t i))
    (hr : ∀ i, Regular (T i) p g) (hu : ∀ i, Unique (T i) (H i)) :
    Can n e t (fun i => matrix (rows (T i) (H i) (M (d i)) (c*s i))) := by
  let len := fun i => c*s i
  have sl : Short n len := ss.mul c
  have fl : FastN n e len := (FastN.const c).mul fs
  let state := fun i j => matrix (rows (T i) (H i) (M (d i)) j)
  have init : Fast n e (fun i => state i 0) :=
    Search.empty_matrix (fun i => rows (T i) (H i) (M (d i)) 0)
  let env := fun z : Idx len => (ext e len z).pair (state z.1 z.2.val)
  let idx := fun z : Idx len => z.2.val
  let G := fun z : Idx len => rows (T z.1) (H z.1) (M (d z.1)) z.2.val
  have hx : Fast (n ∘ Sigma.fst) env (ext e len) := Can.fst _ _
  have ht' := ht.pull Sigma.fst (Fast.fst hx)
  have hh' := hh.pull Sigma.fst (Fast.fst hx)
  have hg : MatrixOK (n ∘ Sigma.fst) (d ∘ Sigma.fst) env idx G :=
    ⟨sl.index,Fast.snd hx,Can.snd _ _⟩
  have hstep := advance_can (s := s ∘ Sigma.fst) (t := t ∘ Sigma.fst) ok h
    (fun z => T z.1) (fun z => H z.1) G ht' hh' hg (ss.comp Sigma.fst)
    (Fast.comp hx (Fast.extend fs len)) (fun z => z.2.isLt) (fun z => htime z.1)
    (fun z => hp z.1) (fun z => hr z.1) (fun z => hu z.1)
  have body : Can (n ∘ Sigma.fst) env (t ∘ Sigma.fst) (fun z => state z.1 (z.2.val+1)) := by
    apply hstep.congr
    intro z; rfl
  exact (Can.iterBound (b := t) sl.poly fl state init htime body).mono (Within.mul sl.slow)

end Boost.Offset.PaSearch
