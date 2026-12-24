/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Harvest
import Submission.Shell.Recover
import Submission.Shell.Mass

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell
open Joint Offset Tensor Turn Pocket RowsOf
open Mid (Bits)
open Mid.FrameBuild (bits_card)

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

variable {G E I : Type} [AddCommGroup G] [AddCommGroup E] [Fintype G] [Fintype E]
  {f d h t o J b p a c k r T v : ℕ} [Fact p.Prime]

end Boost.Shell
