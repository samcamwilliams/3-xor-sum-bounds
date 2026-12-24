/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Strip.Shear
import Submission.Joint.LinearProof

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Paint
open Joint Offset Tensor Strip

structure Contest (X Y : Type) (p a c : ℕ) where
  first : X → Vec p (a+1)
  second : X → Vec p (a+1)
  right : Y → Vec p (a+1)
  goal : X → Vec p c
  want : X → Vec p c
  need : Y → Vec p c
  one : ∀ x, first x (Fin.last a) = 1
  two : ∀ x, second x (Fin.last a) = 1
  last : ∀ y, right y (Fin.last a) = 1

variable {p a c j : ℕ} [Fact p.Prime] {X Y : Type} [Fintype X] [Fintype Y]
  (D : Contest X Y p a c) (M : Rows p j (a+1))

def Contest.valid (x : X) := push M (D.first x) = front j (D.goal x) ∧
  push M (D.second x) = front j (D.want x)

def Contest.pairs := card {x : X // D.valid M x}

def Contest.same := card {x : X // D.valid M x ∧ D.first x = D.second x}

def Contest.singles := assess (fun _ : Y => 1) D.right D.need M

def Contest.score (B W : ℕ) := p^c*D.pairs M + p^(2*(c-j))*B + p^(2*c-j)*W*D.singles M

def SelectGoal : Prop := ∀ {p : ℕ} [Fact p.Prime] {I : Type} {n d c time B W : I → ℕ} {e : I → Val}
    {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] (D : ∀ i, Contest (X i) (Y i) p (d i) (c i)),
    Short n d → FastN n e d → Short n c → FastN n e c → (∀ i, 0 < time i) →
    Poly n (fun i => card (X i)) → Poly n (fun i => card (Y i)) → Poly n W → Poly n B →
    (∀ i j (M : Rows p j (d i+1)), j ≤ c i → p^j*(D i).same M ≤ B i) →
    (∀ {J : Type} (u : J → I) {env : J → Val} {j : J → ℕ} (R : ∀ z, Rows p (j z) (d (u z)+1)),
      Fast (n ∘ u) env (e ∘ u) → MatrixOK (n ∘ u) (fun z => d (u z)+1) env j R → (∀ z, j z ≤ c (u z)) →
      Can (n ∘ u) env (time ∘ u) (fun z => .nat ((D (u z)).score (R z) (B (u z)) (W (u z))))) →
    ∃ R : ∀ i, Rows p (c i) (d i+1), Can n e time (fun i => matrix (R i)) ∧
      ∀ i, p^(2*c i)*((D i).pairs (R i)+ W i*(D i).singles (R i)) ≤
        4^c i*(card (X i)+p^c i*B i+p^c i*W i*card (Y i))

end Boost.Paint
