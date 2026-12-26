/- OPT_12 direct Selection (ρ = 1, no Retune) for 3SUM (Z) < 1.81898960540. -/
/- Modified 2026-12-20 by Jerry Jiaheng Chen (@CubeJerry) with Google Antigravity
   for a 248 ppm row bias and tangent-ray repricing. See PROOF.md. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
/- OPT_12 direct Selection (ρ = 1, no Retune) for 3SUM (Z) < 1.81898960540. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Coupon
import Submission.Chord.CouponNew
import Submission.Chord.Saved
import Submission.Chord.Placed
import Submission.Curve.COP
import Submission.Curve.Aim
import Submission.OAI.LinearAlgebra.SpectralBooks.GeodesicExtension
import Submission.OAI.LinearAlgebra.SpectralBooks.Curvature
import Submission.OAI.LinearAlgebra.SpectralBooks.Fermion.FermionExtract
import Submission.OAI.LinearAlgebra.SpectralBooks.Fermion.WickIdentity

noncomputable section
open scoped Classical NNReal
namespace Boost.Curve
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open SiteTensor

private theorem directSelect (coupon : Boost.Chord.Coupon Boost.Chord.Mirror.dimsNew) :
    Boost.Chord.Selection Boost.Chord.Mirror.dimsNew := by
  intro x y z hx hy hz
  refine ⟨Boost.Chord.Mirror.dimsNew, fun _ _ _ => True, Boost.Chord.Mirror.dimsNew_sound, ?_, trivial, coupon x y z hx hy hz⟩
  intro s t r S T R i j k sn tn rn hs ht hr hT hR cop hi hj hk pi pk ei ek _
  right
  refine ⟨1, zero_le_one, by simp, ?_⟩
  have hl := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) Boost.Chord.Mirror.dimsNew.l)
  have hm := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) Boost.Chord.Mirror.dimsNew.m)
  linarith

private theorem scaled (φ : Character) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    let d := rawWireDistance φ r
    d 1 2 < 1 ∧ d 2 0 < 1 ∧ d 0 1 < 1 ∧
    ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      4 * (y*z*d 1 2 + z*x*d 2 0 + x*y*d 0 1) ≤ (x+y+z)^2 := by
  have e (s t : Fin 3) : rawWireDistance φ r s t = r * rawWireDistance φ 1 s t := by
    simp [rawWireDistance, rawLogPrice]
  have h (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      4 * (y*z*rawWireDistance φ r 1 2 + z*x*rawWireDistance φ r 2 0 + x*y*rawWireDistance φ r 0 1)
        ≤ r * (x+y+z)^2 := by
    rw [e,e 2,e 0]
    linarith only [mul_le_mul_of_nonneg_left (COP φ x y z hx hy hz) hr]
  refine ⟨?_,?_,?_,fun x y z hx hy hz => (h _ _ _ hx hy hz).trans (mul_le_of_le_one_left
    (sq_nonneg _) hr1.le)⟩
  · linarith only [h 0 1 1 le_rfl zero_le_one zero_le_one,hr1]
  · linarith only [h 1 0 1 zero_le_one le_rfl zero_le_one,hr1]
  · linarith only [h 1 1 0 zero_le_one zero_le_one le_rfl,hr1]

theorem placed (φ : Character)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    ∃ (X : Type) (_ : MetricSpace X) (P : SpectralPlacementPrices ℚ X) (a b c o : X),
      (∀ T : Raw.{0} (Fin 3) ℚ, P.price T ![a,b,c] = rawLogPrice φ r T) ∧
      0*dist b c + 26679238996056207897912122293329113619208308082391803435139307351903448281243662045686363586*dist c a + 20420491618043114367984541862901891863417635272134555719479434343571675912387630231197120423*dist a b +
      (69333058032703269157339394633971234974556792750820040878913486691878572240832698434363041252*dist o a + 140262359281058167285591191895095761840513256047640470860615902899684437785626375913223342161*dist o b + 89753549650746383525323936496873126837974428022954596598392921035450248153220328665560161674*dist o c) ≤ 161406065776692199916864644611770471094663599439063095470356746461688400874059582971365152469 := by
  obtain ⟨X,inst,P,p,complete,g,distp,hp⟩ :=
    SpectralPlacementPrices.realize_finite_point_geodesic φ r hr
  have paid (T : Raw.{0} (Fin 3) ℚ) : P.price T p = rawLogPrice φ r T := by
    have e := hp T id
    rw [Function.comp_id, rawLogPrice,ofRaw_eq_iff.mpr T.group_id_equivalent] at e
    exact e
  have dg := paid (Raw.diagonal (Fin 3) ℚ (Fin 2))
  have he := map_natCast (normalizedSpectrum.toRingHom φ) 2
  change φ.val (2 : TensorClass.{0} (Fin 3) ℚ) = 2 at he
  rw [P.price_binaryDiagonal_eq,rawLogPrice,ofRaw_diagonal_fin_eq_natCast] at dg
  have hdg : P.diagonal {p 0,p 1,p 2} = r := by
    simpa [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide,he,
      Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] using dg
  have hc := P.catZero_of_truncatedIdentity g
    (Fermion.truncatedIdentity_of_laurent Fermion.laurentCrossingIdentity)
  obtain ⟨h₀,h₁,h₂,cp⟩ := scaled φ hr hr1
  obtain ⟨o,ho⟩ := Boost.Chord.repriced Boost.Chord.saved (directSelect Boost.Chord.Mirror.couponNw) P hc (p 0) (p 1) (p 2) (hdg.le.trans hr1.le)
    (by rw [distp]; exact h₀) (by rw [distp]; exact h₁) (by rw [distp]; exact h₂)
    (by simp_rw [distp]; exact cp)
  norm_num [Boost.Chord.Mirror.dimsNew] at ho
  refine ⟨X,inst,P,p 0,p 1,p 2,o,?_,by simpa using ho⟩
  rw [show ![p 0,p 1,p 2] = p by funext i; fin_cases i <;> rfl]
  exact paid

end Boost.Curve
