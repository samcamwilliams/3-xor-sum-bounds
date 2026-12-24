# `OPT_12` Technical Breakdown (`3SUM (ℤ)` `< 1.81898960540`)

## Headline Bound

- **Exact 40-digit Farey optimal fraction (`Boost.Joint.Rounding.upper`):**
  `9999999999999999999999690751502664301710 / 5497557528813352946000978989605400000001`
- **Decimal value:** `1.818989605399999999000000...` (strictly below `9094948027 / 5000000000 = 1.81898960540`)
- **Improvement over `bigospeedrun.com` (`18189896065625534032 / 10^19`):** `−1.162553404200 × 10⁻⁹`
- **Improvement over `ErdosMath-432`:** `−4.502553404147 × 10⁻⁹`
- **Farey neighbors (`Boost.Joint.Rounding.optimal`):**
  `a = 1818989605399999999`, `b = 1000000000000000000`, `c = 9999999999999999999999690751502664301710`, `d = 5497557528813352946000978989605400000001`, satisfying `c*b = a*d + 1`, `a + c ≥ 10^40`, `gcd(c, d) = 1`.

## Architecture & Changes vs. `ErdosMath-432`

All `~460` core modules (`Submission/EndStatement.lean`, `OAI/*`, `Tilt/*`, `Lock/*`, `Pocket/*`, `Shell/{Make,Dual,...}`, `Phase/{Burn,Filter,Invariant,...}`, `Joint/Step.lean`, `Chord/{Pillar,Plaza,Plaza0..11,RayBeyond0..4,Net,Center,Coupon}.lean`) are retained verbatim. Unused `Chord/Retune.lean` and `Chord/LocalPrice.lean` are removed. The `OPT_12` update modifies only the parameter tables, direct `Chord` certification, `BL2x2` quadrant subdivision, and joint schedule:

1. **Phase Tables (`Submission/Phase/{Lefttable,Righttable,Pairtable,Bills}.lean`):**
   Re-tuned `OPT_12` `P0_408` phase tables (`scale = 10^420`, `L = 10^110`, `R = 8 * 10^110`, `PHASE_K = 10^105`):
   - `U_left  = 1120347134704647712748876962375974207205243789263104849555713685342507513950284189241676185100757536`
   - `U_right = 630743029790168444188904479931807559282102737499887582910505801881387780561495964464936220672819038`
   - `V_lock  = 408416189863322090998476392183622214668290270390227158533224091834046651401327222553390777328551552`
   - `drop    = 4392390208867517115561081233564016122497158284756681316165029581564531146802304431095948877514` (`≈ 4.392390 × 10⁻⁶`)
   - `gain    = 742514514941923269101074170739957441188364735584114640005712246174611824474795479504765651595` (`≈ 7.425145 × 10⁻⁷`)
2. **Direct `Chord` Dimensions & Nets (`Submission/Chord/{Dimension,Net0..11,Highway{0,1,2,3,6,7}}.lean`):**
   - `dims` (scaled by `10^92`/`10^93`):
     `(a, b, c) ≈ (0.484968104799, 1.0, 0.649304378079)`,
     `(l, m, u, v, w, K) ≈ (0.266792427526, 0.204208094932, 0.693327362384, 1.402620387082, 0.897535457316, 1.614060594533)`.
   - All `60/60` unchanged `RayBeyond0..4` cones pass directly with the new `dims`.
   - All `602/602` `Net0..11` cells pass exact Lean `approve` (adjusting only `t.g`, max bump `3.093 × 10⁻¹¹`).
3. **`BL2x2` Quadrant Subdivision (`Submission/Chord/{Park,HighwayBL0..3,Round}.lean`):**
   - Splits the bottom-left quadrant (`x < units anchor.a ∧ y < units anchor.b`) into 4 sub-boxes (`subOrigin0..3`, `subFit0..3`), each proved by 8 `Expand.road_of` highways (`32/32` roads total) + `park` + exact integer quadratic-shift dominance `fit_shift_le` (keeping `rfl` on `XX, XY, YY` and `signedUnits_le_one`), while the remaining 3 quadrants use `park_three_quads` with `highway0,1,2,3,6,7`.
4. **Curve, Shell, Paint & Joint Schedule:**
   - Updated `Submission/Curve/{Aim,Rank,Places}.lean`, `Submission/Shell/Gate.lean`, `Submission/Paint/{Price,Parameters}.lean`, `Submission/Joint/{FinalParams,FinalSchedule,Final,Rounding}.lean`, `Submission.lean`, and `VerifyTarget.lean`.
   - `block` = 213-digit integer (`100000041158...0005059`), `scale_p = block * 10^106` (319 digits), `time_p = 1818989605399999999 * 10^293` (312 digits), `K_PARAM = 10^99`.
   - Reproducible generator: [`generate_opt12_lean.py`](generate_opt12_lean.py); exact summary JSON: [`opt12_summary.json`](opt12_summary.json).

## Upstream Credits (Apache-2.0)

Tao He (`HtBest/3sum-bound`), Rasmus Østergaard (`ErdosMath-408`/`-432`), Luka Spinoti, Jerry Jiaheng Chen (`@CubeJerry`), Max Petersen (`mvp593/math`), Yilin Liu, and OpenAI (`openai/math`, `Submission/OAI`).
