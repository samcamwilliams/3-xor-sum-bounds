/- Modified 2026-12-24 for OPT_12 (P0_408 + 5-parameter two-sided tilt + direct
   Chord/Net0..11 + BL2x2 quadrant subdivision) proving integer 3SUM < 1.81898960540.
   Extends Rasmus Østergaard (@RasmusRahbekOestergaard-New, ErdosMath #408/#432).
   See README.md and BREAK_OPT12.md. -/
/- Modified 2026-12-20 by Jerry Jiaheng Chen (@CubeJerry) with Google Antigravity
   for a 248 ppm row bias and tangent-ray repricing. See README.md and NOTICE. -/
/- Luka Spinoti (@LSpinoti) is the lead author of the 1.818989614 improvement.
OpenAI Codex generated the two-sided bias argument, Lean changes and checks.
This extends Tao He's construction and proof at HtBest/3sum-bound@1fb7e2d.
See PROOF.md and UPSTREAM.md for the argument and earlier contributions. -/
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE.
Proves the 3SUM exponent
9999999999999999999999690751502664301710/5497557528813352946000978989605400000001
(about 1.81898960539999999900, the least fraction above the RAM rate with a
numerator below 10^40; see Submission/Joint/Rounding.lean), strictly below
bigospeedrun.com #432 (7664170733726644347023833224375176731134/4213421949238103282808948853233199893911),
ErdosMath-432 (7531388806440092185778196555765646833421/4140424313277722594926116369851841948924),
and prove2.me's 15-cone certificate (5726955390640006145986048697141582583517/3148426670490754304737137110053917138137).
The method builds on Section 6 of Yilin Liu, "Deterministic Algorithms for 3SUM
and Min-Plus Convolution over the Reals", hexagon:2612.02029v1, and the
variance bound in Appendix B of Liu's hexagon:2612.01673v1; no result of these
manuscripts is assumed. The geometric rank bounds and the matrix multiplication
bound come from OpenAI's Lean development (openai/math, adapted in
Submission/OAI; Apache-2.0, see Submission/OAI/LICENSE). The RAM compiler,
signed-digit lift and row search (Submission/Boost) build on mvp593/math at
38f05b9eeec5ea9491bd31ed9270068eb155f87e. The original benchmark is by
Anthropic (Submission/EndStatement.lean), based on Alman and Vassilevska
Williams. -/
import Submission.EndStatement
import Submission.Curve.Places
import Submission.Paint.Parameters
import Submission.Joint.Rounding

theorem Race.bound : EndStatement.ThreeSum.SolvedInTime ((9999999999999999999999690751502664301710 : Rat) / 5497557528813352946000978989605400000001) :=
  Boost.Paint.paid Boost.Curve.placed

#print axioms Race.bound

theorem Race.improves :
    (9999999999999999999999690751502664301710 : Rat) / 5497557528813352946000978989605400000001 <
    (7531388806440092185778196555765646833421 : Rat) / 4140424313277722594926116369851841948924 := by
  decide +kernel

#print axioms Race.improves

theorem Race.improves390 :
    (9999999999999999999999690751502664301710 : Rat) / 5497557528813352946000978989605400000001 <
    (3909511745566551144136382736140894016979 : Rat) / 2149276565855631650596795212766415898963 := by
  decide +kernel

#print axioms Race.improves390

theorem Race.beatsLeaderboard :
    (9999999999999999999999690751502664301710 : Rat) / 5497557528813352946000978989605400000001 <
    (18189896065625534032 : Rat) / 10000000000000000000 := by
  decide +kernel

#print axioms Race.beatsLeaderboard

theorem Race.beatsIssue432Exact :
    (9999999999999999999999690751502664301710 : Rat) / 5497557528813352946000978989605400000001 <
    (7664170733726644347023833224375176731134 : Rat) / 4213421949238103282808948853233199893911 := by
  decide +kernel

#print axioms Race.beatsIssue432Exact

theorem Race.beatsProve2MeFan15 :
    (9999999999999999999999690751502664301710 : Rat) / 5497557528813352946000978989605400000001 <
    (5726955390640006145986048697141582583517 : Rat) / 3148426670490754304737137110053917138137 := by
  decide +kernel

#print axioms Race.beatsProve2MeFan15

/-- The target is `Boost.Joint.Rounding.upper`: strictly above the exact RAM rate,
and no rational above that rate with a numerator below `10^40` is smaller. -/
theorem Race.sharp : ((9999999999999999999999690751502664301710 : Rat) / 5497557528813352946000978989605400000001) =
    Boost.Joint.Rounding.upper ∧ Boost.Joint.Rounding.rate < Boost.Joint.Rounding.upper :=
  ⟨rfl, Boost.Joint.Rounding.strict⟩

#print axioms Race.sharp
#print axioms Boost.Joint.Rounding.optimal

theorem Race.belowTarget :
    (9999999999999999999999690751502664301710 : Rat) / 5497557528813352946000978989605400000001 <
    (9094948027 : Rat) / 5000000000 := by
  decide +kernel

#print axioms Race.belowTarget
