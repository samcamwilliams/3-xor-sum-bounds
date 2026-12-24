/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.PaSearch
import Submission.Offset.PaDetect

noncomputable section
open scoped Classical
namespace Boost.Offset

theorem isolated_ok (p g m u w c : ℕ) [Fact p.Prime] (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (hdet : (2*m).factorial*g^(2*m) < p)
    (hsafe : ∀ n d k s t, P n d k s t → k = (u+w)*s ∧ 0 < t ∧
      (2*p)^(c*s)*(n*p^(u*s)*(p^(w*s))^m*d^(2*m)*((2*m).factorial*g^(2*m))^2) < (p^m)^(c*s))
    (h : BatchOK p g u w c P) : IsolatedOK p g P := by
  intro I n d k s t e T H ht hh ss fs hp hr hu
  have hk : k = fun i => (u+w)*s i := funext fun i => (hsafe _ _ _ _ _ (hp i)).1
  subst k
  obtain ⟨M,ok⟩ := menu_exists p m
  let G := fun i => PaSearch.rows (T i) (H i) (M (d i)) (c*s i)
  have htime := fun i => (hsafe _ _ _ _ _ (hp i)).2.1
  have matrix_can := PaSearch.rows_can ok h T H ht hh ss fs htime hp hr hu
  let env := fun i => (e i).pair (matrix (G i))
  have hx : Fast n env e := Can.fst _ _
  have ht' : Ready n d env T := ht.pull id hx
  have hh' : MatrixOK n d env (fun i => (u+w)*s i) H := hh.pull id hx
  have fs' : FastN n env s := Fast.comp hx fs
  have hg : MatrixOK n d env (fun i => c*s i) G :=
    ⟨ss.mul c,(FastN.const c).mul fs',Can.snd _ _⟩
  have hz (i : I) : potential (T i) (H i) (G i) m = 0 :=
    PaSearch.rows_spec _ _ _ hdet (hr i).1 (hu i) (hsafe _ _ _ _ _ (hp i)).2.2
  have finish := detect_ok m h T H G ht' hh' hg ss fs' (fun _ => le_rfl) hp hr hu hz
  exact ((Search.join (Fast.any Can.id _) matrix_can).comp finish).mono
    (.add (.of_le fun _ => le_rfl) (.of_le fun _ => le_rfl))

end Boost.Offset
