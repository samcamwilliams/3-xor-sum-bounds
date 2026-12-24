# Integer 3SUM (`ℤ`) in `O(n^{1.818989605399999999...})` — Lean 4.33.1 Submission Port

Machine-checked Lean `v4.33.1` proof establishing the deterministic word-RAM integer `3SUM` exponent:

```text
9999999999999999999999690751502664301710 / 5497557528813352946000978989605400000001
≈ 1.81898960539999999900
```

This is the **sharpest rational with numerator `< 10^40`** strictly above our exact RAM exponent (`Boost.Joint.Rounding.optimal`), beating:

| Benchmark | Exact Fraction / Value | Margin vs. This Proof |
|---|---|---|
| Target (`< 1.81898960540`) | `9094948027 / 5000000000` | strictly below (`Race.belowTarget`) |
| `bigospeedrun.com` leaderboard (`#432` CI) | `18189896065625534032 / 10^19` | `−1.162553404200 × 10⁻⁹` (`Race.beatsLeaderboard`) |
| `ErdosMath-432` (40-digit Farey) | `7531388806440092185778196555765646833421 / 4140424313277722594926116369851841948924` | `−4.502553404147 × 10⁻⁹` (`Race.improves`) |
| `HtBest/3sum-bound` (`#390`) | `3909511745566551144136382736140894016979 / 2149276565855631650596795212766415898963` | strictly below (`Race.improves390`) |

> **Status note:** Verified locally in Lean `v4.33.1` (`9,647` Lake jobs, zero errors, zero `sorry`/`admit`/custom `axiom`, standard axioms `[propext, Classical.choice, Quot.sound]`; see [`validation.txt`](validation.txt)). External `bigospeedrun.com` CI submission has **not** yet been filed. Note that the proof inherits the vendored `Submission/OAI` (`openai/math`) development for the CAT(0) hyperbolic obstruction geometry and `ω_ℚ ≤ 9/4` (no theorem of `Liu26` or `Zhou26` is assumed).

## Verification

Requires Lean `v4.33.1` (pinned in [`lean-toolchain`](lean-toolchain)):

```bash
lake exe cache get
lake build Submission
lake env lean Submission.lean
lake env lean VerifyTarget.lean
```

### Integrity & Axiom Audit

- `Submission/EndStatement.lean` SHA-256 (byte-identical to upstream):
  `4291e3f05781cea42f9d672ff73ceac1f6d1a0c3021038e94372fa8f7e1ad987`
- Theorems exported in [`Submission.lean`](Submission.lean) and checked in [`VerifyTarget.lean`](VerifyTarget.lean):
  - `Race.bound` — `EndStatement.ThreeSum.SolvedInTime (9999999999999999999999690751502664301710 / 5497557528813352946000978989605400000001)`
  - `Race.beatsLeaderboard` — strictly below `18189896065625534032 / 10^19`
  - `Race.belowTarget` — strictly below `9094948027 / 5000000000 = 1.81898960540`
  - `Race.improves` — strictly below `ErdosMath-432`
  - `Race.improves390` — strictly below `#390`
  - `Race.sharp` & `Boost.Joint.Rounding.optimal` — 40-digit Farey optimality above the exact RAM rate
- Axioms: `[propext, Classical.choice, Quot.sound]` only (recorded verbatim in [`validation.txt`](validation.txt)).

## Summary of Mathematical Changes

See [`BREAK_OPT12.md`](BREAK_OPT12.md) for the exact parameter breakdown (`P0_408` phase tables + 5-parameter `OPT_12` two-sided tilt + direct `#390` `Chord`/`Net0..11` + `BL2x2` quadrant subdivision + `generate_opt12_lean.py`).

## Provenance & Apache-2.0 Attribution

This directory extends upstream Apache-2.0 formalizations (retaining [`LICENSE`](LICENSE), [`LICENSE-3SUM`](LICENSE-3SUM), and [`NOTICE`](NOTICE) verbatim):

- **Tao He (`HtBest/3sum-bound`, `#390`)** — compressed-tensor `3SUM` architecture, `Chord`, `Curve`, `Paint`, `Shell`, `Phase`, `Tilt`, `Lock`, `Offset`.
- **Rasmus Østergaard (`ErdosMath`, `#408`/`#432`) and Luka Spinoti** — `P0_408` `K_2` row bias, `LocalPrice`/`Retune` lineage, and sharp Farey rounding framework.
- **Jerry Jiaheng Chen (`@CubeJerry`)** — 248 ppm row bias and tangent-ray repricing.
- **Max Petersen (`mvp593/math`, `#347`)** — `Submission/Boost` word-RAM compiler and upstream `ThreeSum` modules.
- **Yilin Liu** — site-permutation / local-table framework and App. B variance test.
- **OpenAI (`openai/math`, vendored in `Submission/OAI`)** — CAT(0) geometry, `ω_ℚ ≤ 9/4`, and `COP` inequalities.
