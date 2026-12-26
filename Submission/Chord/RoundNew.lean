/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
/- Single-origin 8-road weak2 park around exact minimizer, shifted lowFit with exact fit_shift_le. -/
import Submission.Chord.DimNew
import Submission.Chord.Park
import Submission.Chord.Plaza
import Submission.Chord.RoadDataNew
import Submission.Chord.RoadNew0
import Submission.Chord.RoadNew1
import Submission.Chord.RoadNew2
import Submission.Chord.RoadNew3
import Submission.Chord.RoadNew4
import Submission.Chord.RoadNew5
import Submission.Chord.RoadNew6
import Submission.Chord.RoadNew7

namespace Boost.Chord.Mirror

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

private theorem coord_eq_units (n : ℕ) : coord n = units (n * 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  simp only [coord, units, BoxValue, numbered, scale]
  push_cast
  ring

theorem roundNew (ok : RangePaid dimsNew anchor lowFit ⟨96080442,104830442,11566080,14066080⟩) :
    Paid dimsNew ⟨96080442,104830442,11566080,14066080⟩ := by
  intro x y z hx hy hz hc
  right
  have cert : savedBy dimsNew.l dimsNew.m dimsNew.u dimsNew.v dimsNew.w dimsNew.K
      (measures dimsNew.a dimsNew.b dimsNew.c (x/z) (y/z)) ≤
      lowFit.actual (x/z - units anchor.a) (y/z - units anchor.b) := by
    have hxl : units (96080442 * 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) ≤ x/z := by
      have := hc.1; rwa [coord_eq_units] at this
    have hyl : units (11566080 * 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) ≤ y/z := by
      have := hc.2.2.1; rwa [coord_eq_units] at this
    have hxr : x/z ≤ units (104830442 * 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
      have := hc.2.1; rwa [coord_eq_units] at this
    have hyr : y/z ≤ units (14066080 * 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
      have := hc.2.2.2; rwa [coord_eq_units] at this
    have hbx : |x/z - units originNew.a| ≤ signedUnits (boxA : ℤ) :=
      abs_sub_units_le_of_bounds hxl hxr (by decide) (by decide)
    have hby : |y/z - units originNew.b| ≤ signedUnits (boxB : ℤ) :=
      abs_sub_units_le_of_bounds hyl hyr (by decide) (by decide)
    have h1 := park (o := originNew) (v := fitNew) (a := (boxA : ℤ)) (b := (boxB : ℤ))
      dimsNew_sound (by decide) (by decide)
      roadNew0 roadNew1 roadNew2 roadNew3 roadNew4 roadNew5 roadNew6 roadNew7
      (x/z) (y/z) (div_pos hx hz) (div_pos hy hz) hbx hby
    have h2 := fit_shift_le (o := anchor) (o' := originNew) (v := lowFit) (v' := fitNew)
      rfl rfl rfl (hbx.trans (signedUnits_le_one (by decide)))
      (hby.trans (signedUnits_le_one (by decide)))
      (by decide +kernel)
    exact h1.trans h2
  obtain ⟨p,hp,hr⟩ := ok _ _ hc
  exact ⟨p,cert.trans hp,hr⟩

end Boost.Chord.Mirror
