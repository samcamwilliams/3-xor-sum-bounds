/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.PlanMath
import Submission.Offset.ShiftGreedy

noncomputable section
open scoped Classical
namespace Boost.Offset
open Tensor

variable {K H I : Type} [AddCommGroup K] [AddCommGroup H] [Fintype K] [Fintype H]
  {L : ℕ} (w : Fin L → K × H) {n m s : I → ℕ} {e : I → Val}
  (M : ∀ i, Fin (m i) → Wrd (Mask L) (s i))

namespace PlanBuild

theorem duels_ok (hs : Short n s) (fs : FastN n e s)
    (hM : ListOK n e (fun i r => vec (M i r))) :
    DuelsOK n e (fun i => rows w (M i)) := by
  intro J p d i j he hi hj
  let len (z : J) := Fintype.card (K × Cube L) ^ s (p z)
  have hl := hs.comp p
  have fl := pullFast p he fs
  have plen : Poly (n ∘ p) len := hl.pow _
  have flen : FastN (n ∘ p) d len := FastN.pow (.const _) fl hl.slow
  have hx : FastV (n ∘ p ∘ Sigma.fst) (ext d len) (fun z => Radix.all (A := K × Cube L)
      (s (p z.1)) z.2) := Radix.all_fast (hl.comp Sigma.fst) (Fast.extend fl len) FastN.idx
  have hc := FastV.map (hl.comp Sigma.fst) (Fast.extend fl len) hx (chart w)
  have fx := Radix.code_fast (hl.comp Sigma.fst) (Fast.extend fl len) hc
  have px := Radix.code_poly (hl.comp (Sigma.fst : Idx len → J))
    (fun z => chart w ∘ Radix.all (s (p z.1)) z.2)
  have fv (r : ∀ z, Fin (m (p z))) (hr : FastN (n ∘ p) d (fun z => (r z).val)) :
      FastV (n ∘ p ∘ Sigma.fst) (ext d len) (fun z => side w (M (p z.1) (r z.1)) z.2) := by
    have hmask : FastV (n ∘ p) d (fun z => M (p z) (r z)) := hM p r he hr
    exact FastV.zip (hl.comp Sigma.fst) (Fast.extend fl len) (Fast.extend hmask len) hx (wing w)
  exact ⟨flen, plen, flen, plen, fx, px, fx, px, fv j hj, fv i hi⟩

end PlanBuild

theorem plan_ok (hs : Short n s) (fs : FastN n e s) (pm : Poly n m) (fm : FastN n e m)
    (hM : ListOK n e (fun i r => vec (M i r))) :
    ∃ d, Can n e (fun i => m i ^ 2 + m i ^ 2 * (2 * Fintype.card (K × Cube L) ^ s i)) d ∧
      PlanOK n d (fun i => plan w (M i)) := by
  let R (i : I) := PlanBuild.rows w (M i)
  let table (i : I) := Val.tab fun j => vec (duelPick (R i) j)
  let d (i : I) := Val.pair (e i) (table i)
  have h := duelPick_ok R hs fs pm fm (PlanBuild.duels_ok w M hs fs hM)
  refine ⟨d, Search.join (Fast.any Can.id _) (h.le fun i =>
    Nat.add_le_add le_rfl (PlanBuild.work_bound w (M i))), ?_, ?_⟩
  · exact hM.pull id (Can.fst _ _)
  · intro J p env r hd hr
    have ht : Fast (n ∘ p) env (table ∘ p) := Fast.snd hd
    exact Fast.get (f := fun j t => vec (duelPick (R (p j)) t)) ht r hr (pm.comp p)

end Boost.Offset
