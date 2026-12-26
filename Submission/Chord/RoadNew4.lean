/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
/- Weak2 road certificate 4 for single-origin park around the exact minimizer. -/
import Submission.Chord.DimNew
import Submission.Chord.Expand
import Submission.Chord.Weaked
import Submission.Chord.RoadDataNew

namespace Boost.Chord.Mirror

set_option maxRecDepth 50000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 10000

theorem roadNew4 : road dimsNew originNew fitNew (-44018644803455725281021862137071532939458270114456451493054238691307415673487719974743759877302231351769160996445637075533880) 0 (-44018644803455725281021862137071532939458270114456451493054238691307415673487719974743759877302231351769160996445637075533880) (-13283222385116920408139389733044810156514203178108199777041183023843889948506615263673301590308210950931197479824867708632056) :=
  Expand.road_of_weak3 (by decide +kernel)

end Boost.Chord.Mirror
