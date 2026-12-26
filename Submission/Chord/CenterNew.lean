/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.RoundNew
import Submission.Chord.Plaza

namespace Boost.Chord.Mirror

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem basePaidNw : Paid dimsNew ⟨96080442,104830442,11566080,14066080⟩ := roundNew centerPaid

end Boost.Chord.Mirror
