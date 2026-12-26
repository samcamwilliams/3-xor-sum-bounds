/- OPT_12 direct rates for 3SUM (Z) < 1.81898960540. -/
/- Modified 2026-12-20 by Jerry Jiaheng Chen (@CubeJerry) with Google Antigravity
   for a 248 ppm row bias and tangent-ray repricing. See PROOF.md. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
/- OPT_12 direct rates for 3SUM (Z) < 1.81898960540. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Curve.COP
import Submission.Curve.Extract
noncomputable section
open scoped Classical NNReal
namespace Boost.Curve
open OAI.LinearAlgebra.SpectralBooks
open SiteTensor

abbrev Character := normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) ℚ → _ → Prop)

def Aim : Prop := ∀ (φ : Character)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1),
    ∃ (X : Type) (_ : MetricSpace X) (P : SpectralPlacementPrices ℚ X) (a b c o : X),
      (∀ T : Raw.{0} (Fin 3) ℚ, P.price T ![a,b,c] = rawLogPrice φ r T) ∧
      0*dist b c + 26679238996056207897912122293329113619208308082391803435139307351903448281243662045686363586*dist c a + 20420491618043114367984541862901891863417635272134555719479434343571675912387630231197120423*dist a b +
      (69333058032703269157339394633971234974556792750820040878913486691878572240832698434363041252*dist o a + 140262359281058167285591191895095761840513256047640470860615902899684437785626375913223342161*dist o b + 89753549650746383525323936496873126837974428022954596598392921035450248153220328665560161674*dist o c) ≤ 161406065776692199916864644611770471094663599439063095470356746461688400874059582971365152469

end Boost.Curve
