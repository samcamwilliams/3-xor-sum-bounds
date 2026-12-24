/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Tilt.Means

noncomputable section
open Finset
namespace Boost.Turn.Tilt

theorem blue_card : Valid := by unfold Valid; decide +kernel
theorem diag_local : Diagonal := by unfold Diagonal; decide +kernel
set_option maxHeartbeats 4000000 in
theorem mix_local : Mixed := by unfold Mixed; decide +kernel

end Boost.Turn.Tilt
