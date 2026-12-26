# Integer 3SUM (`ℤ`) in `O(n^{1.81898960414532175187...})` — Lean 4.33.1 Submission

Machine-checked Lean `v4.33.1` proof establishing the deterministic word-RAM integer `3SUM` exponent:

```text
1883799112582219444554276157557467858643 / 1035629400129171912428911630540604384195
≈ 1.8189896041453217518723551339528867196809723894433
```

This is the **sharpest rational with numerator `< 10^40`** strictly above our exact RAM exponent (`Boost.Joint.Rounding.optimal`), beating:

| Benchmark | Exact Fraction / Value | Margin vs. This Proof |
|---|---|---|
| `bigospeedrun.com` `#433` (`OPT_12`) | `9999999999999999999999690751502664301710 / 5497557528813352946000978989605400000001` | `−1.254678247128 × 10⁻⁹` (`Race.beatsIssue433Exact`) |
| `prove2.me` `opt12_6054` | `1.8189896054` | `−1.2546782 × 10⁻⁹` (vs `ds17_6041453218`) |
| `bigospeedrun.com` `#432` CI | `18189896065625534032 / 10^19` | strictly below (`Race.beatsLeaderboard`) |
| `ErdosMath-432` (40-digit Farey) | `7531388806440092185778196555765646833421 / 4140424313277722594926116369851841948924` | strictly below (`Race.improves`) |
| `HtBest/3sum-bound` (`#390`) | `3909511745566551144136382736140894016979 / 2149276565855631650596795212766415898963` | strictly below (`Race.improves390`) |

> **Status note:** Verified locally in Lean `v4.33.1` (zero errors, zero `sorry`/`admit`/custom `axiom`, standard axioms `[Classical.choice, Quot.sound, propext]`; see [`validation.txt`](validation.txt)). Note that the proof inherits the vendored `Submission/OAI` (`openai/math`) development for the CAT(0) hyperbolic obstruction geometry and `ω_ℚ ≤ 9/4` (no theorem of `Liu26` or `Zhou26` is assumed).

## Verification

Requires Lean `v4.33.1` (pinned in [`lean-toolchain`](lean-toolchain)):

```bash
lake exe cache get
lake build Submission
lake env lean Submission.lean
lake env lean VerifyTarget.lean
lake env lean Prove2MeCheck.lean
```

### Integrity & Axiom Audit

- `Submission/EndStatement.lean` SHA-256 (byte-identical to upstream):
  `4291e3f05781cea42f9d672ff73ceac1f6d1a0c3021038e94372fa8f7e1ad987`
- Theorems exported in [`Submission.lean`](Submission.lean) and checked in [`VerifyTarget.lean`](VerifyTarget.lean):
  - `Race.bound` — `EndStatement.ThreeSum.SolvedInTime (1883799112582219444554276157557467858643 / 1035629400129171912428911630540604384195)`
  - `Race.beatsIssue433Exact` — strictly below `#433` (`OPT_12`)
  - `Race.beatsLeaderboard` — strictly below `18189896065625534032 / 10^19`
  - `Race.belowTarget` — strictly below `9094948027 / 5000000000 = 1.81898960540`
  - `Race.improves` — strictly below `ErdosMath-432`
  - `Race.improves390` — strictly below `#390`
  - `Race.sharp` & `Boost.Joint.Rounding.optimal` — 40-digit Farey optimality above the exact RAM rate
- Prove2Me finite decimal lifts checked in [`Prove2MeCheck.lean`](Prove2MeCheck.lean):
  - `TrulySubquadratic3SUM.ds17_6041453218` — `EndStatement.ThreeSum.SolvedInTime 1.8189896041453218`
  - `TrulySubquadratic3SUM.ds17_6042` — `EndStatement.ThreeSum.SolvedInTime 1.8189896042`
- Axioms: `[Classical.choice, Quot.sound, propext]` only (recorded verbatim in [`validation.txt`](validation.txt)).

## Summary of Mathematical Changes (vs. `#433` `OPT_12`)

Discovered autonomously by a 30-agent DeepSeek-4.1-Flash optimization swarm (`w14/fine_w17ext`, record `#17` of 17 strictly improving verified records):

1. **`weak3` 2D quadratic-SOS road certificate (`Submission/Chord/Weaked.lean`)** — extends coefficient-nonnegativity road certification (`Expand.ok`) by allowing negative linear slice coefficients `c01` (`u`) and `c10` (`t`) when dominated by the positive quadratic form `c00 + c01*u + c10*t + c02*u^2 + c11*t*u + c20*t^2` via an exact integer discriminant/SOS check (`okWeak3`, `road_of_weak3`).
2. **Single-origin 8-road park around the exact minimizer (`Submission/Chord/{DimNew,RoadDataNew,RoadNew0..7,RoundNew,CenterNew,NetNew*,RayBeyondNew*,CouponNew}.lean`)** — replaces `OPT_12`'s 4-quadrant `BL2x2` subdivision (38 roads) with a tighter single-origin 8-road park (`originNew`, `fitNew`, `boxA`, `boxB`) using `road_of_weak3`, while keeping `dimsNew.a..c` identical to `OPT_12` so `Boost.Chord.Mirror.centerPaid` is reused verbatim. Re-certifies the exterior net (`602` leaf tickets across `NetNew0..11`) and 5 exterior cone layers (`RayBeyondNew0..4`).
3. **Arbitrary-table two-sided phase tilt and repricing (`Submission/Phase/*`, `Submission/Curve/{Aim,Places,Rank}.lean`, `Submission/Paint/*`, `Submission/Shell/Gate.lean`, `Submission/Joint/*`)** — retunes the two-sided tilt tables, direct chord rates, ribbon rank exponents, and final schedule/Farey rounding to match the sharper pointwise bound.

## Provenance & Apache-2.0 Attribution

This directory extends upstream Apache-2.0 formalizations (retaining [`LICENSE`](LICENSE), [`LICENSE-3SUM`](LICENSE-3SUM), and [`NOTICE`](NOTICE) verbatim):

- **Autonomous 30-agent DeepSeek-4.1-Flash swarm (`w14/fine_w17ext`, 2026-12-26)** — `weak3` quadratic-SOS road certificate, single-origin 8-road park, arbitrary-table two-sided phase tilt, and retuned schedule/Farey bound.
- **Sam Williams (`@samcamwilliams`, `OPT_12`, `#433`)** — `P0_408` + 5-parameter two-sided tilt + `BL2x2` quadrant subdivision baseline (`faf1024870d8c479ca7d1e226ff79d67769aeb2a`).
- **Tao He (`HtBest/3sum-bound`, `#390`)** — compressed-tensor `3SUM` architecture, `Chord`, `Curve`, `Paint`, `Shell`, `Phase`, `Tilt`, `Lock`, `Offset`.
- **Rasmus Østergaard (`ErdosMath`, `#408`/`#432`) and Luka Spinoti** — `P0_408` `K_2` row bias, `LocalPrice`/`Retune` lineage, and sharp Farey rounding framework.
- **Jerry Jiaheng Chen (`@CubeJerry`)** — 248 ppm row bias and tangent-ray repricing.
- **Max Petersen (`mvp593/math`, `#347`)** — `Submission/Boost` word-RAM compiler and upstream `ThreeSum` modules.
- **Yilin Liu** — site-permutation / local-table framework and App. B variance test.
- **OpenAI (`openai/math`, vendored in `Submission/OAI`)** — CAT(0) geometry, `ω_ℚ ≤ 9/4`, and `COP` inequalities.
- **Anthropic (`Submission/EndStatement.lean`)** — benchmark statement based on Alman and Vassilevska Williams.
