/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.JoinDefs
import Submission.Boost.TensorLoop

noncomputable section
open scoped Classical
namespace Boost.Offset.Join
open Finset

def code (x y : ℕ) := (x+y)*(x+y) + x

theorem code_eq {x y u v : ℕ} : code x y = code u v ↔ x = u ∧ y = v := by
  constructor
  · unfold code
    intro h
    have hs : x+y = u+v := by
      rcases lt_trichotomy (x+y) (u+v) with hl|hl|hl
      · nlinarith [Nat.mul_self_le_mul_self (show x+y+1 ≤ u+v from hl)]
      · exact hl
      · nlinarith [Nat.mul_self_le_mul_self (show u+v+1 ≤ x+y from hl)]
    rw [hs] at h
    omega
  · rintro ⟨rfl,rfl⟩; rfl

variable {I : Type} {n a b l : I → ℕ} {e : I → Val}

theorem code_fast (fa : FastN n e a) (fb : FastN n e b) :
    FastN n e (fun i => code (a i) (b i)) :=
  ((fa.add fb).mul (fa.add fb)).add fa

theorem code_poly (pa : Poly n a) (pb : Poly n b) : Poly n (fun i => code (a i) (b i)) :=
  ((pa.add pb).mul (pa.add pb)).add pa

def total {a : ℕ} (x w : Fin a → ℕ) (k : ℕ) := ∑ u, if x u = k then w u else 0

def histN {a : ℕ} (x w : Fin a → ℕ) := Val.arr fun k => .nat (total x w k)

theorem histN_can (x w : ∀ i, Fin (a i) → ℕ) (fa : FastN n e a) (pa : Poly n a)
    (fx : FastN (n ∘ Sigma.fst) (ext e a) (fun j => x j.1 j.2))
    (px : Poly (n ∘ Sigma.fst) (fun j : Idx a => x j.1 j.2))
    (fw : FastN (n ∘ Sigma.fst) (ext e a) (fun j => w j.1 j.2)) :
    Can n e a (fun i => histN (x i) (w i)) := by
  apply (Can.histFast pa fa x (fun i j => w i j) px (Fast.pair fx fw)).congr
  intro i; simp [Val.hist, histN, total, Val.nat, Nat.cast_ite]

theorem histN_get {x w : ∀ i, Fin (a i) → ℕ}
    (hd : Fast n e (fun i => histN (x i) (w i))) (fk : FastN n e b) (pk : Poly n b) :
    FastN n e (fun i => total (x i) (w i) (b i)) :=
  Fast.read (arr := fun i k => .nat (total (x i) (w i) k)) hd fk pk

def pref {a : ℕ} (x t w : Fin a → ℕ) (k q : ℕ) :=
  ∑ u, if x u = k ∧ t u < q then w u else 0

def slot {a : ℕ} (x t : Fin a → ℕ) (j : ℕ) (u : Fin a) := code (x u) (t u / 2^j)

def tree {a : ℕ} (x t w : Fin a → ℕ) (l : ℕ) :=
  Val.tab fun j : Fin l => histN (slot x t j.val) w

def piece {a : ℕ} (x t w : Fin a → ℕ) (k q j : ℕ) :=
  if q / 2^j % 2 = 1 then total (slot x t j) w (code k (q / 2^j - 1)) else 0

theorem piece_sum_aux {a : ℕ} (x t w : Fin a → ℕ) (k q l : ℕ) :
    (∑ j : Fin l, piece x t w k q j.val) +
      (∑ u, if x u = k ∧ t u / 2^l < q / 2^l then w u else 0) = pref x t w k q := by
  induction l with
  | zero => simp [pref]
  | succ l ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, add_assoc]
    refine Eq.trans ?_ ih
    congr 1
    unfold piece total slot
    split_ifs with h
    · rw [← sum_add_distrib]
      apply sum_congr rfl
      intro u _
      simp only [code_eq, pow_succ, ← Nat.div_div_eq_div_mul]
      generalize t u / 2^l = b, q / 2^l = c at *
      split_ifs <;> omega
    · rw [zero_add]
      apply sum_congr rfl
      intro u _
      simp only [pow_succ, ← Nat.div_div_eq_div_mul]
      generalize t u / 2^l = b, q / 2^l = c at *
      split_ifs <;> omega

theorem piece_sum {a : ℕ} (x t w : Fin a → ℕ) (k q l : ℕ) (hq : q < 2^l) :
    (∑ j : Fin l, piece x t w k q j.val) = pref x t w k q := by
  simpa [Nat.div_eq_of_lt hq] using piece_sum_aux x t w k q l

theorem tree_can (x t w : ∀ i, Fin (a i) → ℕ) (fa : FastN n e a) (pa : Poly n a)
    (fl : FastN n e l) (sl : Short n l)
    (fx : FastN (n ∘ Sigma.fst) (ext e a) (fun j => x j.1 j.2))
    (px : Poly (n ∘ Sigma.fst) (fun j : Idx a => x j.1 j.2))
    (ft : FastN (n ∘ Sigma.fst) (ext e a) (fun j => t j.1 j.2))
    (pt : Poly (n ∘ Sigma.fst) (fun j : Idx a => t j.1 j.2))
    (fw : FastN (n ∘ Sigma.fst) (ext e a) (fun j => w j.1 j.2)) :
    Can n e a (fun i => tree (x i) (t i) (w i) (l i)) := by
  let p := (Sigma.fst : Idx l → I)
  let r := (Sigma.fst : Idx (a ∘ p) → Idx l)
  let z (j : Idx (a ∘ p)) : Idx a := ⟨p (r j),j.2⟩
  have he' : Fast (n ∘ p) (ext e l) (e ∘ p) := Can.fst _ _
  have he : Fast (n ∘ p ∘ r) (ext (ext e l) (a ∘ p)) (ext e a ∘ z) :=
    Fast.pair (Fast.extend he' (a ∘ p)) (FastN.idx (n := n ∘ p) (len := a ∘ p))
  have fj : FastN (n ∘ p ∘ r) (ext (ext e l) (a ∘ p)) (fun j => (r j).2.val) :=
    Fast.extend FastN.idx _
  have fd := FastN.div (Fast.comp he (Fast.pull ft z))
    ((FastN.const 2).pow fj (sl.index.comp r).slow) (pt.comp z) ((sl.index.comp r).pow 2)
  have hh := histN_can (a := a ∘ p) (fun j => slot (x (p j)) (t (p j)) j.2.val)
    (fun j => w (p j)) (Fast.extend fa l) (pa.comp p)
    (code_fast (Fast.comp he (Fast.pull fx z)) fd)
    (code_poly (px.comp z) ((pt.comp z).mono fun _ => Nat.div_le_self ..))
    (Fast.comp he (Fast.pull fw z))
  have h := Can.tabBound (b := fun i => a i + 1) sl.poly fl
    (fun i j => histN (slot (x i) (t i) j.val) (w i)) (fun _ => by omega)
    (hh.le fun _ => Nat.le_succ _)
  apply h.mono
  obtain ⟨c,hc⟩ := sl.slow
  exact ⟨c,fun i => by rw [mul_comm]; exact Nat.mul_le_mul_right _ (hc i)⟩

theorem tree_get {x t w : ∀ i, Fin (a i) → ℕ} {k q : I → ℕ}
    (hd : Fast n e (fun i => tree (x i) (t i) (w i) (l i)))
    (fl : FastN n e l) (sl : Short n l) (fk : FastN n e k) (pk : Poly n k)
    (fq : FastN n e q) (hq : ∀ i, q i < 2 ^ l i) :
    FastN n e (fun i => pref (x i) (t i) (w i) (k i) (q i)) := by
  let p := (Sigma.fst : Idx l → I)
  have hm := Fast.get (len := l ∘ p)
    (f := fun j r => histN (slot (x (p j)) (t (p j)) r.val) (w (p j)))
    (Fast.extend hd l) (fun j => j.2) FastN.idx (sl.poly.comp p)
  have pq : Poly n q := (sl.pow 2).mono fun i => (hq i).le
  have fd : FastN (n ∘ p) (ext e l) (fun j => q (p j) / 2^j.2.val) :=
    FastN.div (Fast.extend fq l) ((FastN.const 2).pow FastN.idx sl.index.slow)
      (pq.comp p) (sl.index.pow 2)
  have pd : Poly (n ∘ p) (fun j => q (p j) / 2^j.2.val) :=
    (pq.comp p).mono fun _ => Nat.div_le_self ..
  have odd := (fd.mod (.const 2) pd (.const 2)).eq (.const 1)
    (pd.mono fun _ => Nat.mod_le ..) (.const 1)
  have ht := histN_get (x := fun j => slot (x (p j)) (t (p j)) j.2.val)
    (w := fun j => w (p j)) hm (code_fast (Fast.extend fk l) (fd.sub (.const 1) pd (.const 1)))
    (code_poly (pk.comp p) (pd.mono fun _ => Nat.sub_le ..))
  have hp : FastN (n ∘ p) (ext e l)
      (fun j => piece (x (p j)) (t (p j)) (w (p j)) (k (p j)) (q (p j)) j.2.val) :=
    odd.iteN ht (.const 0)
  apply ((Can.sum sl.poly fl (fun i j => piece (x i) (t i) (w i) (k i) (q i) j.val)
    hp.cast).fast sl.slow).congr
  intro i
  rw [Val.nat, ← Nat.cast_sum, piece_sum _ _ _ _ _ _ (hq i)]

end Boost.Offset.Join
