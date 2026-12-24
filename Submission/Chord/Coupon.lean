/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.RayBeyond0
import Submission.Chord.RayBeyond1
import Submission.Chord.RayBeyond2
import Submission.Chord.RayBeyond3
import Submission.Chord.RayBeyond4
import Submission.Chord.Net
import Submission.Chord.Center

namespace Boost.Chord.Mirror

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem coupon : Coupon dims := by
  have paid0 := basePaid
  have paid1 := extend paid0 fullBeyond0 layer1
  have paid2 := extend paid1 fullBeyond1 layer2
  have paid3 := extend paid2 fullBeyond2 layer3
  have paid4 := extend paid3 fullBeyond3 layer4
  exact conclude paid4 fullBeyond4

#print axioms coupon

end Boost.Chord.Mirror
