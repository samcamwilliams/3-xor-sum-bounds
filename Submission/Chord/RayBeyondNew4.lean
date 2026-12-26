/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.DimNew
import Submission.Chord.Expand

namespace Boost.Chord.Mirror

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

private theorem rayBeyondN40 : cone dimsNew 0 ⟨110150442,12816080,100000000⟩ ⟨128028385,12816080,127572943⟩ ⟨1,0,0⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyondN41 : cone dimsNew 0 ⟨128028385,12816080,127572943⟩ ⟨1,0,0⟩ ⟨1,0,1⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyondN42 : cone dimsNew 0 ⟨128028385,12816080,127572943⟩ ⟨100455442,12816080,110681966⟩ ⟨1,0,1⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyondN43 : cone dimsNew 0 ⟨100455442,12816080,110681966⟩ ⟨1,0,1⟩ ⟨0,0,1⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyondN44 : cone dimsNew 0 ⟨100455442,12816080,110681966⟩ ⟨100455442,16840614,108049068⟩ ⟨0,0,1⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyondN45 : cone dimsNew 0 ⟨100455442,16840614,108049068⟩ ⟨0,0,1⟩ ⟨0,1,2⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyondN46 : cone dimsNew 0 ⟨100455442,16840614,108049068⟩ ⟨100455442,15586080,100000000⟩ ⟨0,1,2⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyondN47 : cone dimsNew 0 ⟨100455442,15586080,100000000⟩ ⟨0,1,2⟩ ⟨0,1,0⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyondN48 : cone dimsNew 0 ⟨100455442,15586080,100000000⟩ ⟨105995442,15586080,100000000⟩ ⟨0,1,0⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyondN49 : cone dimsNew 0 ⟨105995442,15586080,100000000⟩ ⟨0,1,0⟩ ⟨2,1,0⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyondN410 : cone dimsNew 0 ⟨105995442,15586080,100000000⟩ ⟨110150442,12816080,100000000⟩ ⟨2,1,0⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyondN411 : cone dimsNew 0 ⟨110150442,12816080,100000000⟩ ⟨2,1,0⟩ ⟨1,0,0⟩ :=
  Expand.cone_of (by decide +kernel)

theorem fullBeyondN4 : Beyond dimsNew 0 ⟨90760442,110150442,10046080,15586080⟩ :=
  (cones (o := originRay) (by decide) (by decide) (by decide)).2 ⟨
    ⟨9695000, 27572943, by decide, by decide, by decide, by decide, by decide, rayBeyondN40, rayBeyondN41⟩,
    ⟨27572943, 10681966, by decide, by decide, by decide, by decide, by decide, rayBeyondN42, rayBeyondN43⟩,
    ⟨10681966, 4024534, by decide, by decide, by decide, by decide, by decide, rayBeyondN44, rayBeyondN45⟩,
    ⟨4024534, 2770000, by decide, by decide, by decide, by decide, by decide, rayBeyondN46, rayBeyondN47⟩,
    ⟨2770000, 2770000, by decide, by decide, by decide, by decide, by decide, rayBeyondN48, rayBeyondN49⟩,
    ⟨2770000, 9695000, by decide, by decide, by decide, by decide, by decide, rayBeyondN410, rayBeyondN411⟩⟩

end Boost.Chord.Mirror
