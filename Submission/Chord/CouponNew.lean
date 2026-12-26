/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.RayBeyondNew0
import Submission.Chord.RayBeyondNew1
import Submission.Chord.RayBeyondNew2
import Submission.Chord.RayBeyondNew3
import Submission.Chord.RayBeyondNew4
import Submission.Chord.NetNew
import Submission.Chord.CenterNew

namespace Boost.Chord.Mirror

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem couponNw : Coupon dimsNew := by
  have paid0 := basePaidNw
  have paid1 := extend paid0 fullBeyondN0 layerN1
  have paid2 := extend paid1 fullBeyondN1 layerN2
  have paid3 := extend paid2 fullBeyondN2 layerN3
  have paid4 := extend paid3 fullBeyondN3 layerN4
  exact conclude paid4 fullBeyondN4

end Boost.Chord.Mirror
