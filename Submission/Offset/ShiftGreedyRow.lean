/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.ShiftGreedyMath

noncomputable section
open scoped Classical
namespace Boost.Offset.Greedy
open Tensor

variable {C I : Type} [Fintype C] [AddCommGroup C] {n m s : I → ℕ} {e : I → Val}
    {R : ∀ i, Fin (m i) → Fin (m i) → Duel C (s i)}

omit [AddCommGroup C] in
theorem duels_pull (hR : DuelsOK n e R) {J : Type} (p : J → I) {d : J → Val}
    (he : Fast (n ∘ p) d (e ∘ p)) : DuelsOK (n ∘ p) d (fun z => R (p z)) := by
  intro K q f i j hd
  exact hR (p ∘ q) i j (pullFast q hd he)

private theorem hist_mass {D : ∀ i, Duel C (s i)} (hs : Short n s) (fs : FastN n e s)
    (h : DuelOK n e D) : MassOK n e (fun i => (D i).work) (fun i => (D i).hist) :=
  diff_ok (fun i => (D i).X) (fun i => (D i).Y) (fun i => (D i).l) (fun i => (D i).r)
    hs fs h.pa h.fa h.pb h.fb h.px h.fx h.py h.fy h.fl h.fr

private theorem hist_poly {D : ∀ i, Duel C (s i)} (h : DuelOK n e D) :
    Poly n (fun i => ∑ z, (D i).hist z) :=
  (h.pa.mul h.pb).mono fun i => diff_sum_le (D i).X (D i).Y (D i).l (D i).r

private theorem poly_sum (pm : Poly n m) (f : ∀ i, Fin (m i) → ℕ)
    (hf : Poly (n ∘ Sigma.fst) (fun z : Idx m => f z.1 z.2)) : Poly n (fun i => ∑ j, f i j) := by
  obtain ⟨k,hk⟩ := hf
  apply (pm.mul (((Poly.self n).add (.const 2)).pow k)).mono
  intro i
  calc
    _ ≤ ∑ _ : Fin (m i), (n i + 2) ^ k := Finset.sum_le_sum fun j _ => hk ⟨i,j⟩
    _ = _ := by simp

theorem score_poly (hR : DuelsOK n e R) (pm : Poly n m) {u : ∀ i, Fin (m i)}
    (fu : FastN n e (fun i => (u i).val)) (v : ∀ i, Fin (m i) → Wrd C (s i)) :
    Poly n (fun i => ∑ z, score (R i) (u i) (v i) z) := by
  have he : Fast (n ∘ Sigma.fst) (ext e m) (e ∘ Sigma.fst) := Can.fst _ _
  have h1 := hist_poly (hR Sigma.fst (fun z => u z.1) (fun z => z.2) he (Fast.extend fu m) FastN.idx)
  have h2 := hist_poly (hR Sigma.fst (fun z => z.2) (fun z => u z.1) he FastN.idx (Fast.extend fu m))
  simp_rw [total]
  apply poly_sum pm
  apply (h1.add h2).mono
  intro z
  split <;> simp

theorem sum_can (pm : Poly n m) (fm : FastN n e m) (f t : ∀ i, Fin (m i) → ℕ)
    (body : Can (n ∘ Sigma.fst) (ext e m) (fun z => t z.1 z.2) (fun z => .nat (f z.1 z.2))) :
    Can n e (fun i => ∑ j, (t i j + 1)) (fun i => .nat (∑ j, f i j)) := by
  let wt (i : I) (j : Fin (m i)) : ℤ := f i j
  have h := Can.hist (e := e) pm (fun _ _ => 0) wt (fun z => t z.1 z.2) (.const 0)
    ((Can.pair (Can.const 0) body).le (by simp))
  have r := Can.read (n := n) (fun i k => Val.num (∑ j, if (0 : ℕ) = k then wt i j else 0))
    (fun _ => 0) (.const 0)
  have hs := Can.comp (Can.pair (Can.comp (Fast.pair Can.id fm) h) (Can.const 0)) r
  simpa only [if_true, zero_add, add_zero, wt, Val.nat, Nat.cast_sum] using hs

private theorem pair_can (hs : Short n s) (fs : FastN n e s) (pm : Poly n m) (hR : DuelsOK n e R)
    {u j : ∀ i, Fin (m i)} (fu : FastN n e (fun i => (u i).val)) (fj : FastN n e (fun i => (j i).val))
    {w v : ∀ i, Wrd C (s i)} (fw : FastV n e w) (fv : FastV n e v)
    {k : I → ℕ} (fk : FastN n e k) (hk : ∀ i, k i ≤ s i) :
    Can n e (fun i => price (R i) (u i) (j i)) (fun i => .nat (if j i < u i then
      mass (R i (u i) (j i)).hist (w i - v i) (k i) +
      mass (R i (j i) (u i)).hist (v i - w i) (k i) else 0)) := by
  have h1 := hist_mass hs fs (hR id u j Can.id fu fj) id (fun i => w i - v i) k Can.id
    (FastV.sub hs fs fw fv) fk hk
  have h2 := hist_mass hs fs (hR id j u Can.id fj fu) id (fun i => v i - w i) k Can.id
    (FastV.sub hs fs fv fw) fk hk
  have sum := Search.post (Can.pair h1 h2) (FastN.add (Can.fst _ _) (Can.snd _ _))
  have lt : FastP n e (fun i => j i < u i) :=
    fj.lt fu (pm.mono fun i => (j i).isLt.le) (pm.mono fun i => (u i).isLt.le)
  apply Can.cond lt
  · refine ((sum.weaken Subtype.val).le ?_).congr ?_
    · intro z
      simp [price, z.property]
    · intro z
      simp [z.property]
  · apply (Fast.any (FastN.const 0) _).congr
    intro z
    simp [z.property]

theorem score_ok (hs : Short n s) (fs : FastN n e s) (pm : Poly n m) (fm : FastN n e m)
    (hR : DuelsOK n e R) {u : ∀ i, Fin (m i)} (fu : FastN n e (fun i => (u i).val))
    {v : ∀ i, Fin (m i) → Wrd C (s i)} (fv : Fast n e (fun i => .tab fun j => vec (v i j))) :
    MassOK n e (fun i => cost (R i) (u i)) (fun i => score (R i) (u i) (v i)) := by
  intro J p d w k he fw fk hk
  simp_rw [mass_score]
  apply sum_can (pm.comp p) (pullFast p he fm) _ (fun i => price (R (p i)) (u (p i)))
  let len := m ∘ p
  let q (z : Idx len) := p z.1
  have hx : Fast ((n ∘ p) ∘ Sigma.fst) (ext d len) (e ∘ q) := Fast.extend he len
  have hv : FastV ((n ∘ p) ∘ Sigma.fst) (ext d len) (fun z => v (q z) z.2) :=
    Fast.get (len := m ∘ q) (f := fun z j => vec (v (q z) j)) (pullFast q hx fv)
      (fun z => z.2) (FastN.idx (n := n ∘ p) (len := len) (e := d)) (pm.comp q)
  exact pair_can (u := fun z => u (q z)) (j := fun z => z.2) (w := fun z => w z.1)
    (k := k ∘ Sigma.fst) (hs.comp q) (pullFast q hx fs) (pm.comp q) (duels_pull hR q hx)
    (pullFast q hx fu) (FastN.idx (n := n ∘ p) (len := len) (e := d))
    (Fast.extend fw len) hv (Fast.extend fk len) (fun z => hk z.1)

end Boost.Offset.Greedy
