/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.ExceptDefs

noncomputable section
open scoped Classical
namespace Boost.Offset
variable {C : Type} [Fintype C] [AddCommGroup C] {m s : ℕ}
    (R : Fin m → Fin m → Duel C s)

namespace Greedy

def price (i j : Fin m) := if j < i then (R i j).work + (R j i).work else 0

def cost (i : Fin m) := ∑ j, (price R i j + 1)

def score (i : Fin m) (v : Fin m → Wrd C s) (z : Wrd C s) :=
  ∑ j, if j < i then (R i j).hist (z - v j) + (R j i).hist (v j - z) else 0

def update (i : Fin m) (v : Fin m → Wrd C s) :=
  Function.update v i (pick false (score R i v))

def run : ℕ → Fin m → Wrd C s
  | 0 => 0
  | k+1 => if h : k < m then update R ⟨k,h⟩ (run k) else run k

end Greedy

def duelPick := Greedy.run R m

end Boost.Offset
