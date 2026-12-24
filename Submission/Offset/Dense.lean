/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.DenseInputs
import Submission.Offset.Scatter

noncomputable section
open scoped Classical
namespace Boost.Offset
open Tensor Boost.Offset.Dense

variable {K H E C I : Type} [AddCommGroup K] [AddCommGroup H] [AddCommGroup C]
    [Fintype K] [Fintype H] [Fintype E] [Fintype C]
    {L : ℕ} (w : Fin L → K × H) {n s m t : I → ℕ} {e : I → Val}
    {P : ∀ i, Plan (K × H) L (m i) (s i)} {D : ∀ i, Job (K × H) E C (s i)}
    {a b : ∀ i, Wrd (K × H) (s i)} {δ : ∀ i, Fin (m i) → Wrd C (s i)}

private theorem read_dense (hs : Short n s) (fs : FastN n e s) (pm : Poly n m)
    (hP : PlanOK n e P) (hD : JobOK n e D) (fa : FastV n e a) (fb : FastV n e b)
    (hd : ListOK n e (fun i j => vec (δ i j))) (scale : ℕ) (hscale : 0 < scale) :
    AnswersOK n (fun i => .pair (e i) (tabZ (fun z => (scale : ℤ) ^ s i *
      aggregate w (P i) (D i) (a i) (b i) (δ i) z)))
      (fun i => dense w (P i) (D i) (a i) (b i) (δ i)) := by
  intro J p d r z he hr hz
  have hs' := hs.comp p
  have fs' : FastN (n ∘ p) d (s ∘ p) := pullFast p he.fst fs
  have fq := query_ok w hs fs hP hD fa fb hd p r z he.fst hr hz
  let Q (j : J) := dense w (P (p j)) (D (p j)) (a (p j)) (b (p j)) (δ (p j)) (r j) (z j)
  let S (j : J) := (scale : ℤ) ^ s (p j)
  have val : FastZ (n ∘ p) d (fun j => S j * Q j) := by
    apply (tabZ_get (f := fun j z' => (scale : ℤ) ^ s (p j) *
      aggregate w (P (p j)) (D (p j)) (a (p j)) (b (p j)) (δ (p j)) z') hs' fs' he.snd fq).congr
    intro j
    exact congrArg (fun v => Val.num (S j * v))
      (aggregate_query w (P (p j)) (D (p j)) (a (p j)) (b (p j)) (δ (p j)) (r j) (z j))
  have fd : FastZ (n ∘ p) d S := by
    simpa only [S, Nat.cast_pow, Function.comp_def] using
      (FastN.cast (FastN.pow (FastN.const scale) fs' hs'.slow))
  have pd : Poly (n ∘ p) (fun j => (S j).natAbs) := by
    simpa only [S, Int.natAbs_pow, Int.natAbs_natCast, Function.comp_def] using hs'.pow scale
  have pv : Poly (n ∘ p) (fun j => (Q j).natAbs) := by
    obtain ⟨B, pB, hB⟩ := hD.bound
    exact ((pm.mul ((hs.pow (Fintype.card E)).mul (pB.mul pB))).comp p).mono fun j =>
      dense_bound w _ _ _ _ _ _ (hB (p j)) _ _
  apply (val.div fd (by simpa only [Int.natAbs_mul] using pd.mul pv) pd).congr
  intro j
  simp [S, Q, hscale.ne']

variable [Nonempty E]

theorem dense_ok [DecidableEq C] {q r R : ℕ}
    (hm : Submission.MMIntBilinear (Fintype.card K) q (Fintype.card E) r)
    (hv : Fintype.card (Cube L) ≤ Fintype.card H * q)
    (hc : Cheap (fun x y z : C => if x + y = z then 1 else 0) R)
    (hr : 0 < r) (hR : 0 < R) (hs : Short n s) (fs : FastN n e s)
    (pm : Poly n m) (fm : FastN n e m) (hP : PlanOK n e P) (hD : JobOK n e D)
    (fa : FastV n e a) (fb : FastV n e b) (hd : ListOK n e (fun i j => vec (δ i j)))
    (hc₁ : ∀ i, m i * Fintype.card (Cube L × E) ^ s i ≤ t i)
    (hc₂ : ∀ i, bilinCost (X K H E C) (Y L E C) (Z K L C)
      (Fin (2 * Fintype.card H * r * R)) (s i) ≤ t i) :
    ∃ d, Can n e t d ∧ AnswersOK n d (fun i => dense w (P i) (D i) (a i) (b i) (δ i)) := by
  let N := 2 * Fintype.card H * r * R
  have hn : 0 < N := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) Fintype.card_pos) hr) hR
  have : Nonempty (Fin N) := ⟨⟨0, hn⟩⟩
  obtain ⟨scale, hscale, A, B, F, h⟩ := Dense.rank w hm hv hc
  refine ⟨_, keep ?_, read_dense w hs fs pm hP hD fa fb hd scale hscale⟩
  let f := fun i => first (D i) (a i)
  let g := fun i => scat (key w (P i) (D i) (b i) (δ i)) (weight w (P i) (D i) (b i))
  have cf : Can n e t (fun i => tabZ (f i)) :=
    (first_ok hs fs hD fa).le fun i => (le_max_of_le_left (le_max_left ..)).trans (hc₂ i)
  have cg : Can n e t (fun i => tabZ (g i)) := by
    apply (scat_ok (fun i => key w (P i) (D i) (b i) (δ i))
      (fun i => weight w (P i) (D i) (b i)) hs fs pm fm
      (by intro J p d r z he hr hz; exact key_ok w hs fs hP hD fb hd p r z he hr hz)
      (weight_ok w hs fs hP hD fb)).mono
    exact Within.add (.of_le hc₁)
      (.of_le fun i => (le_max_of_le_left (le_max_right ..)).trans (hc₂ i))
  apply serial (keep (parallel cf cg))
  exact (bilin_scaled_ok A B F scale (Dense.tensor w) h f g hs (Fast.comp (Can.fst _ _) fs)
    (Fast.fst (Can.snd _ _)) (Fast.snd (Can.snd _ _))).le hc₂

end Boost.Offset
