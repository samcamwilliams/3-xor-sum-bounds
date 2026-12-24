/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.ExceptBatch
import Submission.Offset.ExceptBounds
import Submission.Offset.ExceptFast

noncomputable section
open scoped Classical
namespace Boost.Offset
open Boost.Offset.Except

variable {I K H C E : Type} {n m s : I → ℕ} {e : I → Val} {L : ℕ}
  [Fintype K] [Fintype H] [Fintype C] [Fintype E]
  [AddCommGroup K] [AddCommGroup H] [AddCommGroup C]
  (cap : ℕ) (w : Fin L → K × H) (P : ∀ i, Plan (K × H) L (m i) (s i))
  (D : ∀ i, Job (K × H) E C (s i)) (a b : ∀ i, Wrd (K × H) (s i))
  (δ : ∀ i, Fin (m i) → Wrd C (s i))

theorem planDuels_ok (hs : Short n s) (fs : FastN n e s)
    (hp : PlanOK n e P) (hd : JobOK n e D) (fa : FastV n e a) (fb : FastV n e b) :
    DuelsOK n e (fun i => planDuels cap w (P i) (D i) (a i) (b i)) := by
  intro J p env i j he fi fj
  exact duels_ok (n := n) (e := e) (L := fun i => lSide cap w (P i) (D i) (a i))
    (R := fun i => rSide cap w (P i) (D i) (a i) (b i))
    (lSide_ok cap w P D a hs fs hp hd fa) (rSide_ok cap w P D a b hs fs hp hd fa fb) p i j he fi fj

theorem correction_ok (hs : Short n s) (fs : FastN n e s) (pm : Poly n m) (fm : FastN n e m)
    (hp : PlanOK n e P) (hd : JobOK n e D) (fa : FastV n e a) (fb : FastV n e b)
    (hδ : ListOK n e (fun i j => vec (δ i j))) :
    ∃ d, Can n e (fun i => m i * m i + duelWork (planDuels cap w (P i) (D i) (a i) (b i)) +
      duelHits (planDuels cap w (P i) (D i) (a i) (b i)) (δ i)) d ∧
      AnswersOK n d (fun i => correction w (P i) (D i) (a i) (b i) (δ i)) := by
  obtain ⟨d,hc,h⟩ := sideAnswers_ok merge (fun i => lSide cap w (P i) (D i) (a i))
    (fun i => rSide cap w (P i) (D i) (a i) (b i)) δ hs fs pm fm
    (lSide_ok cap w P D a hs fs hp hd fa) (rSide_ok cap w P D a b hs fs hp hd fa fb) hδ
  refine ⟨d,hc,?_⟩
  simpa only [correction_eq] using h

#print axioms planDuels_ok
#print axioms correction_ok

end Boost.Offset
