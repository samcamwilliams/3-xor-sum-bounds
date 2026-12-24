/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
/- OPT_12 BL2x2 partition for 3SUM (Z) < 1.81898960540. -/
import Submission.Chord.Pillar
import Submission.Chord.Park
import Submission.Chord.Highway0
import Submission.Chord.Highway1
import Submission.Chord.Highway2
import Submission.Chord.Highway3
import Submission.Chord.Highway6
import Submission.Chord.Highway7
import Submission.Chord.HighwayBL0
import Submission.Chord.HighwayBL1
import Submission.Chord.HighwayBL2
import Submission.Chord.HighwayBL3

namespace Boost.Chord.Mirror

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

private theorem coord_eq_units (n : ℕ) : coord n = units (n * 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  simp only [coord, units, BoxValue, numbered, scale]
  push_cast
  ring

theorem round (ok : RangePaid dims anchor lowFit ⟨96080442,104830442,11566080,14066080⟩) : Paid dims ⟨96080442,104830442,11566080,14066080⟩ := by
  intro x y z hx hy hz hc
  right
  have cert : savedBy dims.l dims.m dims.u dims.v dims.w dims.K (measures dims.a dims.b dims.c (x/z) (y/z)) ≤
      lowFit.actual (x/z - units anchor.a) (y/z - units anchor.b) := by
    by_cases h3 : units anchor.a ≤ x/z ∨ units anchor.b ≤ y/z
    · have cmp : |x/z-units anchor.a| ≤ signedUnits 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ∧ |y/z-units anchor.b| ≤ signedUnits 14285710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
        have hor : (hull (atCoord 96080442) (atCoord 104830442)).mem (x/z) :=
          (coord_mem _).between (coord_mem _) hc.1 hc.2.1
        have vert : (hull (atCoord 11566080) (atCoord 14066080)).mem (y/z) :=
          (coord_mem _).between (coord_mem _) hc.2.2.1 hc.2.2.2
        have m := hor.sub (units_mem anchor.a)
        have n := vert.sub (units_mem anchor.b)
        have ra := signedUnits_mem 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
        have rb := signedUnits_mem 14285710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
        rw [abs_le,abs_le]
        exact ⟨⟨(neg_mem ra).le m (by decide +kernel),m.le ra (by decide +kernel)⟩,
          ⟨(neg_mem rb).le n (by decide +kernel),n.le rb (by decide +kernel)⟩⟩
      exact park_three_quads (o := anchor) (v := lowFit) (a := 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (b := 14285710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        dims_sound (by decide) (by decide) highway0 highway1 highway2 highway3 highway6 highway7
        (x/z) (y/z) (div_pos hx hz) (div_pos hy hz) h3 cmp.1 cmp.2
    · push Not at h3
      have hxl : units 960804420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ x/z := by
        have := hc.1; rwa [coord_eq_units] at this
      have hyl : units 115660800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ y/z := by
        have := hc.2.2.1; rwa [coord_eq_units] at this
      have hxr : x/z ≤ units 1004878754559219397082864061458725208979686305834490036575980422316219472768330192479202772223102495593098898401080645595159864 := h3.1.le
      have hyr : y/z ≤ units 127385008165153725611993151721679631029979938394748960732764964133309961463967809474493684459606240095944296855051858066629369 := h3.2.le
      rcases le_total (x/z) (units 982841587279609698541432030729362604489843152917245018287990211158109736384165096239601386111551247796549449200540322797579932) with hxM | hxM <;> rcases le_total (y/z) (units 121522904082576862805996575860839815514989969197374480366382482066654980731983904737246842229803120047972148427525929033314684) with hyM | hyM
      ·
        have hbx : |x/z - units subOrigin0.a| ≤ signedUnits 11018583639804849270716015364681302244921576458622509143995105579054868192082548119800693055775623898274724600270161398789967 :=
          abs_sub_units_le_of_bounds hxl hxM (by decide) (by decide)
        have hby : |y/z - units subOrigin0.b| ≤ signedUnits 2931052041288431402998287930419907757494984598687240183191241033327490365991952368623421114901560023986074213762964516657343 :=
          abs_sub_units_le_of_bounds hyl hyM (by decide) (by decide)
        have h1 := park (o := subOrigin0) (v := subFit0) (a := 11018583639804849270716015364681302244921576458622509143995105579054868192082548119800693055775623898274724600270161398789967) (b := 2931052041288431402998287930419907757494984598687240183191241033327490365991952368623421114901560023986074213762964516657343)
          dims_sound (by decide) (by decide) bl0_r0 bl0_r1 bl0_r2 bl0_r3 bl0_r4 bl0_r5 bl0_r6 bl0_r7
          (x/z) (y/z) (div_pos hx hz) (div_pos hy hz) hbx hby
        have h2 := fit_shift_le (o := anchor) (o' := subOrigin0) (v := lowFit) (v' := subFit0)
          rfl rfl rfl (hbx.trans (signedUnits_le_one (by decide)))
          (hby.trans (signedUnits_le_one (by decide)))
          (by decide +kernel)
        exact h1.trans h2
      ·
        have hbx : |x/z - units subOrigin2.a| ≤ signedUnits 11018583639804849270716015364681302244921576458622509143995105579054868192082548119800693055775623898274724600270161398789967 :=
          abs_sub_units_le_of_bounds hxl hxM (by decide) (by decide)
        have hby : |y/z - units subOrigin2.b| ≤ signedUnits 2931052041288431402998287930419907757494984598687240183191241033327490365991952368623421114901560023986074213762964516657344 :=
          abs_sub_units_le_of_bounds hyM hyr (by decide) (by decide)
        have h1 := park (o := subOrigin2) (v := subFit2) (a := 11018583639804849270716015364681302244921576458622509143995105579054868192082548119800693055775623898274724600270161398789967) (b := 2931052041288431402998287930419907757494984598687240183191241033327490365991952368623421114901560023986074213762964516657344)
          dims_sound (by decide) (by decide) bl2_r0 bl2_r1 bl2_r2 bl2_r3 bl2_r4 bl2_r5 bl2_r6 bl2_r7
          (x/z) (y/z) (div_pos hx hz) (div_pos hy hz) hbx hby
        have h2 := fit_shift_le (o := anchor) (o' := subOrigin2) (v := lowFit) (v' := subFit2)
          rfl rfl rfl (hbx.trans (signedUnits_le_one (by decide)))
          (hby.trans (signedUnits_le_one (by decide)))
          (by decide +kernel)
        exact h1.trans h2
      ·
        have hbx : |x/z - units subOrigin1.a| ≤ signedUnits 11018583639804849270716015364681302244921576458622509143995105579054868192082548119800693055775623898274724600270161398789967 :=
          abs_sub_units_le_of_bounds hxM hxr (by decide) (by decide)
        have hby : |y/z - units subOrigin1.b| ≤ signedUnits 2931052041288431402998287930419907757494984598687240183191241033327490365991952368623421114901560023986074213762964516657343 :=
          abs_sub_units_le_of_bounds hyl hyM (by decide) (by decide)
        have h1 := park (o := subOrigin1) (v := subFit1) (a := 11018583639804849270716015364681302244921576458622509143995105579054868192082548119800693055775623898274724600270161398789967) (b := 2931052041288431402998287930419907757494984598687240183191241033327490365991952368623421114901560023986074213762964516657343)
          dims_sound (by decide) (by decide) bl1_r0 bl1_r1 bl1_r2 bl1_r3 bl1_r4 bl1_r5 bl1_r6 bl1_r7
          (x/z) (y/z) (div_pos hx hz) (div_pos hy hz) hbx hby
        have h2 := fit_shift_le (o := anchor) (o' := subOrigin1) (v := lowFit) (v' := subFit1)
          rfl rfl rfl (hbx.trans (signedUnits_le_one (by decide)))
          (hby.trans (signedUnits_le_one (by decide)))
          (by decide +kernel)
        exact h1.trans h2
      ·
        have hbx : |x/z - units subOrigin3.a| ≤ signedUnits 11018583639804849270716015364681302244921576458622509143995105579054868192082548119800693055775623898274724600270161398789967 :=
          abs_sub_units_le_of_bounds hxM hxr (by decide) (by decide)
        have hby : |y/z - units subOrigin3.b| ≤ signedUnits 2931052041288431402998287930419907757494984598687240183191241033327490365991952368623421114901560023986074213762964516657344 :=
          abs_sub_units_le_of_bounds hyM hyr (by decide) (by decide)
        have h1 := park (o := subOrigin3) (v := subFit3) (a := 11018583639804849270716015364681302244921576458622509143995105579054868192082548119800693055775623898274724600270161398789967) (b := 2931052041288431402998287930419907757494984598687240183191241033327490365991952368623421114901560023986074213762964516657344)
          dims_sound (by decide) (by decide) bl3_r0 bl3_r1 bl3_r2 bl3_r3 bl3_r4 bl3_r5 bl3_r6 bl3_r7
          (x/z) (y/z) (div_pos hx hz) (div_pos hy hz) hbx hby
        have h2 := fit_shift_le (o := anchor) (o' := subOrigin3) (v := lowFit) (v' := subFit3)
          rfl rfl rfl (hbx.trans (signedUnits_le_one (by decide)))
          (hby.trans (signedUnits_le_one (by decide)))
          (by decide +kernel)
        exact h1.trans h2
  obtain ⟨p,hp,hr⟩ := ok _ _ hc
  exact ⟨p,cert.trans hp,hr⟩

end Boost.Chord.Mirror
