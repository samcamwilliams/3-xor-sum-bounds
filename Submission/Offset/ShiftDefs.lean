/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Radix
import Submission.Boost.SearchTests

noncomputable section
open scoped Classical
namespace Boost.Offset

variable {A : Type} [Fintype A] {s : ℕ}

def mass (F : (Fin s → A) → ℕ) (v : Fin s → A) (k : ℕ) : ℕ :=
  ∑ x, if ∀ t, t.val < k → x t = v t then F x else 0

def MassOK {I : Type} (n : I → ℕ) (e : I → Val) (b : I → ℕ) {s : I → ℕ}
    (F : ∀ i, (Fin (s i) → A) → ℕ) : Prop :=
  ∀ {J : Type} (p : J → I) {d : J → Val} (v : ∀ j, Fin (s (p j)) → A) (k : J → ℕ),
    Fast (n ∘ p) d (e ∘ p) → FastV (n ∘ p) d v → FastN (n ∘ p) d k →
    (∀ j, k j ≤ s (p j)) → Can (n ∘ p) d (b ∘ p) (fun j => .nat (mass (F (p j)) (v j) (k j)))

def diff {a b : ℕ} [Sub A] (X : Fin a → ℕ) (Y : Fin b → ℕ)
    (l : Fin a → Fin s → A) (r : Fin b → Fin s → A) (z : Fin s → A) : ℕ :=
  ∑ u, ∑ v, if X u = Y v ∧ l u - r v = z then 1 else 0

namespace Shift

def put (v : Fin s → A) (j : Fin s) (q : Fin (Fintype.card A)) :=
  Function.update v j ((Fintype.equivFin A).symm q)

def good (maximize : Bool) (F : (Fin s → A) → ℕ) (v : Fin s → A) (j : Fin s)
    (q : Fin (Fintype.card A)) : Prop :=
  if maximize then mass F v j.val ≤ Fintype.card A * mass F (put v j q) (j.val+1)
  else Fintype.card A * mass F (put v j q) (j.val+1) ≤ mass F v j.val

variable [Nonempty A]

def step (maximize : Bool) (F : (Fin s → A) → ℕ) (v : Fin s → A) (j : Fin s) : Fin s → A :=
  put v j (Search.select Fintype.card_pos (good maximize F v j))

def walk (maximize : Bool) (F : (Fin s → A) → ℕ) : ℕ → Fin s → A
  | 0 => fun _ => Classical.arbitrary A
  | k+1 => if h : k < s then step maximize F (walk maximize F k) ⟨k,h⟩ else walk maximize F k

end Shift

def pick [Nonempty A] (maximize : Bool) (F : (Fin s → A) → ℕ) : Fin s → A :=
  Shift.walk maximize F s

end Boost.Offset
