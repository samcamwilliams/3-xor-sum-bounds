/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Dimension
import Submission.Chord.Expand

namespace Boost.Chord.Mirror

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

private theorem rayBeyond40 : cone dims 0 ⟨110150442,12816080,100000000⟩ ⟨128028385,12816080,127572943⟩ ⟨1,0,0⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyond41 : cone dims 0 ⟨128028385,12816080,127572943⟩ ⟨1,0,0⟩ ⟨1,0,1⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyond42 : cone dims 0 ⟨128028385,12816080,127572943⟩ ⟨100455442,12816080,110681966⟩ ⟨1,0,1⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyond43 : cone dims 0 ⟨100455442,12816080,110681966⟩ ⟨1,0,1⟩ ⟨0,0,1⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyond44 : cone dims 0 ⟨100455442,12816080,110681966⟩ ⟨100455442,16840614,108049068⟩ ⟨0,0,1⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyond45 : cone dims 0 ⟨100455442,16840614,108049068⟩ ⟨0,0,1⟩ ⟨0,1,2⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyond46 : cone dims 0 ⟨100455442,16840614,108049068⟩ ⟨100455442,15586080,100000000⟩ ⟨0,1,2⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyond47 : cone dims 0 ⟨100455442,15586080,100000000⟩ ⟨0,1,2⟩ ⟨0,1,0⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyond48 : cone dims 0 ⟨100455442,15586080,100000000⟩ ⟨105995442,15586080,100000000⟩ ⟨0,1,0⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyond49 : cone dims 0 ⟨105995442,15586080,100000000⟩ ⟨0,1,0⟩ ⟨2,1,0⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyond410 : cone dims 0 ⟨105995442,15586080,100000000⟩ ⟨110150442,12816080,100000000⟩ ⟨2,1,0⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem rayBeyond411 : cone dims 0 ⟨110150442,12816080,100000000⟩ ⟨2,1,0⟩ ⟨1,0,0⟩ :=
  Expand.cone_of (by decide +kernel)

theorem fullBeyond4 : Beyond dims 0 ⟨90760442,110150442,10046080,15586080⟩ :=
  (cones (o := originRay) (by decide) (by decide) (by decide)).2 ⟨
    ⟨9695000, 27572943, by decide, by decide, by decide, by decide, by decide, rayBeyond40, rayBeyond41⟩,
    ⟨27572943, 10681966, by decide, by decide, by decide, by decide, by decide, rayBeyond42, rayBeyond43⟩,
    ⟨10681966, 4024534, by decide, by decide, by decide, by decide, by decide, rayBeyond44, rayBeyond45⟩,
    ⟨4024534, 2770000, by decide, by decide, by decide, by decide, by decide, rayBeyond46, rayBeyond47⟩,
    ⟨2770000, 2770000, by decide, by decide, by decide, by decide, by decide, rayBeyond48, rayBeyond49⟩,
    ⟨2770000, 9695000, by decide, by decide, by decide, by decide, by decide, rayBeyond410, rayBeyond411⟩⟩

end Boost.Chord.Mirror
