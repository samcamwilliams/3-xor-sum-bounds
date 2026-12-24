/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Radix

noncomputable section
open scoped Classical
namespace Boost.Offset

abbrev Cube (L : ℕ) := Fin L → Bool

def clip {L : ℕ} (i : Finset (Fin L)) (v : Cube L) : Cube L :=
  fun t => if t ∈ i then v t else false

def bits {G : Type} [AddCommGroup G] {L : ℕ} (w : Fin L → G) (v : Cube L) : G :=
  ∑ t, if v t then w t else 0

def col {X Y : Type} [Fintype X] (f : X → Y) : ℕ :=
  ∑ x, ∑ y, if f x = f y then 1 else 0

variable {K H : Type} [AddCommGroup K] [AddCommGroup H] {L : ℕ}

def chart (w : Fin L → K × H) (z : K × Cube L) := bits w z.2 + (z.1,0)

def wing (w : Fin L → K × H) (i : Finset (Fin L)) (z : K × Cube L) :=
  bits w (clip i z.2)

end Boost.Offset
