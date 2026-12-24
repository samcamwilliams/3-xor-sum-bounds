/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Phase.Offer
import Submission.Phase.Concentration
import Submission.Phase.Counted
import Submission.Phase.Typical
import Submission.Phase.Wide
import Submission.Phase.Weighted

namespace Boost.Phase

theorem complete : Lemmas :=
  ⟨product_mass,tight,tightPair,counted,close,typical,weighted,shortened,wide⟩

#print axioms complete
#print axioms offer

end Boost.Phase
