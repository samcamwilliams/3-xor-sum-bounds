/- OPT_12 direct rates for 3SUM (Z) < 1.81898960540. -/
/- Modified 2026-12-20 by Jerry Jiaheng Chen (@CubeJerry) with Google Antigravity
   for a 248 ppm row bias and tangent-ray repricing. See PROOF.md. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
/- OPT_12 direct rates for 3SUM (Z) < 1.81898960540. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.DenseRank
import Submission.Curve.Aim
import Submission.OAI.LinearAlgebra.SpectralBooks.TriangleSemiperimeter
import Submission.Curve.Extract
import Submission.Band.Price
import Submission.Offset.AddRank

noncomputable section
namespace Boost.Curve
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open Fintype (card)
open Filter Topology Offset
open scoped NNReal Classical


private theorem log_card {A : Type} [Fintype A] [Nonempty A] {N k : ℕ} (h : card A ≤ N ^ k) :
    Real.logb 2 (card A) ≤ (k : ℝ) * Real.logb 2 N := by
  have h' : (card A : ℝ) ≤ (N : ℝ)^k := by exact_mod_cast h
  have H := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (show (0:ℝ) < card A by exact_mod_cast Fintype.card_pos) h'
  rwa [Real.logb_pow] at H

variable {X Y O E W V I : Type} [Fintype I] [Nonempty I] [Fintype X] [Fintype Y] [Fintype O]
  [Fintype E] [Fintype W] [Fintype V] [Nonempty X] [Nonempty Y] [Nonempty O]
  [Nonempty E] [Nonempty W] [Nonempty V]

set_option maxHeartbeats 1600000 in
private theorem ribbon_bound (placed : Aim) {N : ℕ} (hN : 2 ≤ N) (D : X → Y → O → E → W → I → ℤ)
    (hx : card X ≤ N ^ 22233327418603946891442730477740229491930849396293681724294744996403448047201406157479557243) (hy : card Y ≤ N ^ 63074310654690175627411814203544013218766119940562793163253613683546799871976666619873798088) (ho : card O ≤ N ^ 119841867663015052917606650032193869977095620775505915141136468556112761873238745682026221738)
    (he : card E ≤ N ^ 53358477992112415795824244586658227238416616164783606870278614703806896562487324091372727172) (hw : card W ≤ N ^ 0) (hv : card V ≤ N ^ 0) (hi : card I ≤ N ^ 40840983236086228735969083725803783726835270544269111438958868687143351824775260462394240846)
    (φ : Character) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    rawLogPrice φ r (ofThree (fun x y z => (ribbon (V := V) D x y z : ℚ))) ≤
      161406065776692199916864644611770471094663599439063095470356746461688400874059582971365152469 * Real.logb 2 N := by
  obtain ⟨Z,inst,P,a,b,c,p,prices,pay⟩ := placed φ hr hr1
  rw [← prices]
  have hn := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  have ex := mul_le_mul_of_nonneg_right (log_card hx) (dist_nonneg (x := a) (y := p))
  have ey := mul_le_mul_of_nonneg_right (log_card hy) (dist_nonneg (x := c) (y := p))
  have eo := mul_le_mul_of_nonneg_right (log_card ho) (dist_nonneg (x := b) (y := p))
  have ee := mul_le_mul (log_card he) (P.diagonal_triangle_le_half_perimeter a c p)
    (P.diagonal_nonneg _) (by positivity)
  have ew := mul_le_mul (log_card hw) (P.diagonal_triangle_le_half_perimeter b c p)
    (P.diagonal_nonneg _) (by positivity)
  have ev := mul_le_mul_of_nonneg_right (log_card hv) (dist_nonneg (x := b) (y := c))
  have ei := mul_le_mul (log_card hi) (P.diagonal_triangle_le_half_perimeter a b p)
    (P.diagonal_nonneg _) (by positivity)
  have R := ribbon_price (V := V) D P a b c p
  norm_num only [Nat.cast_ofNat, Nat.cast_zero, dist_comm p a,dist_comm p b,dist_comm p c,dist_comm c a] at ex ey eo ee ew ev ei pay
  linarith only [ex,ey,eo,ee,ew,ev,ei,R,mul_le_mul_of_nonneg_right pay hn]

theorem ribbon_rank (placed : Aim) {N t : ℕ} (hN : 2 ≤ N) (b : N ^ 161406065776692199916864644611770471094663599439063095470356746461688400874059582971365152469 < t) (D : X → Y → O → E → W → I → ℤ)
    (hx : card X ≤ N ^ 22233327418603946891442730477740229491930849396293681724294744996403448047201406157479557243) (hy : card Y ≤ N ^ 63074310654690175627411814203544013218766119940562793163253613683546799871976666619873798088) (ho : card O ≤ N ^ 119841867663015052917606650032193869977095620775505915141136468556112761873238745682026221738)
    (he : card E ≤ N ^ 53358477992112415795824244586658227238416616164783606870278614703806896562487324091372727172) (hw : card W ≤ 1) (hv : card V ≤ 1) (hi : card I ≤ N ^ 40840983236086228735969083725803783726835270544269111438958868687143351824775260462394240846) :
    PowerCheap (ribbon (V := V) D) t := by
  apply extract
  intro φ
  let T := ofThree (fun x y z => (ribbon (V := V) D x y z : ℚ))
  have H : Real.logb 2 (φ.val (ofRaw T) : ℝ) ≤ 161406065776692199916864644611770471094663599439063095470356746461688400874059582971365152469 * Real.logb 2 N := by
    have lim : Tendsto (fun r : ℝ => r) (𝓝[<] (1:ℝ)) (𝓝 1) := nhdsWithin_le_nhds
    rw [← one_mul (Real.logb 2 (φ.val (ofRaw T) : ℝ))]
    apply le_of_tendsto (lim.mul_const _)
    filter_upwards [lim.eventually (le_mem_nhds (by norm_num : (0:ℝ)<1)),
      self_mem_nhdsWithin] with r hr hr1
    exact ribbon_bound placed hN D hx hy ho he hw hv hi φ hr hr1
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have lim : (φ.val (ofRaw T) : ℝ) ≤ (N:ℝ) ^ (161406065776692199916864644611770471094663599439063095470356746461688400874059582971365152469:ℕ) := by
    by_contra! h
    have e := Real.logb_lt_logb (by norm_num : (1:ℝ)<2) (by positivity) h
    rw [Real.logb_pow, Nat.cast_ofNat] at e
    exact e.not_ge H
  exact lim.trans_lt (by exact_mod_cast b)

theorem power_prod {A B C A' B' C' : Type} {T : A → B → C → ℤ} {U : A' → B' → C' → ℤ}
    {r s : ℕ} (h : PowerCheap T r) (g : Cheap U s) :
    PowerCheap (fun (x : A × A') (y : B × B') (z : C × C') => T x.1 y.1 z.1 * U x.2 y.2 z.2)
      (r*s) := by
  obtain ⟨k,hk,b⟩ := h
  refine ⟨k,hk,?_⟩
  rw [mul_pow]
  obtain ⟨L,hL,α,β,γ,H⟩ := b.prod (g.pow k)
  let pair {I J : Type} (x : Fin k → I × J) := (Prod.fst ∘ x,Prod.snd ∘ x)
  refine ⟨L,hL,fun i x => α i (pair x), fun i y => β i (pair y), fun z i => γ (pair z) i,?_⟩
  intro x y z
  simp only [H,Finset.prod_mul_distrib,pair,Function.comp_apply]

end Boost.Curve
