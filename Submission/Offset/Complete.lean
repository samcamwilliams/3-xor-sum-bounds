/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.Rates

noncomputable section
open scoped Classical
namespace Boost.Offset
open Tensor
open Fintype (card)

variable {K H G E C I : Type} [Fintype K] [Fintype H] [Fintype G] [Fintype E] [Fintype C]
    [AddCommGroup K] [AddCommGroup H] [AddCommGroup G] [AddCommGroup C]
    {L cap B M T q r R : ℕ} {n m s : I → ℕ} {e : I → Val}

def LocalOK (w : Fin L → K × H) (E C : Type) [Fintype E] [Fintype C] [AddCommGroup C]
    (cap B M T : ℕ) : Prop :=
  ∀ {I : Type} {n s : I → ℕ} {e : I → Val}
    (P : ∀ i, Plan (K × H) L (M ^ s i) (s i)) (D : ∀ i, Job (K × H) E C (s i))
    (a b : ∀ i, Wrd (K × H) (s i)),
    Short n s → FastN n e s → PlanOK n e P → JobOK n e D → FastV n e a → FastV n e b →
    (∀ i, load cap (P i).masks ≤ (M ^ s i) ^ 2 * B ^ s i) →
    ∃ out, Can n e (fun i => T ^ s i) out ∧ AnswersOK n out (fun i j z =>
      (D i).count (leftAt w (a i) z) (rightAt w (P i) (b i) j z))

def packed {s : ℕ} (D : Job G E C s) (x : Wrd (G × G) s) :=
  D.count (Prod.fst ∘ x) (Prod.snd ∘ x)

omit [Fintype G] [Fintype C] in
theorem packed_bound {s : ℕ} (D : Job G E C s) {u : ℕ}
    (h : ∀ x y, (D.wf x y).natAbs ≤ u ∧ (D.wg x y).natAbs ≤ u) (x : Wrd (G × G) s) :
    (packed D x).natAbs ≤ card E ^ s * (u * u) := by
  unfold packed Job.count
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Wrd E s, u * u := by
      apply Finset.sum_le_sum
      intro y _
      split
      · rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (h _ _).1 (h _ _).2
      · simp
    _ = _ := by simp [Wrd]

omit [Fintype C] in
theorem unpack {D : ∀ i, Job G E C (s i)} (hs : Short n s) (fs : FastN n e s)
    (hd : Fast n e (fun i => tabZ (packed (D i)))) :
    TableOK n e (fun i x y => .num ((D i).count x y)) := by
  intro J p d x y he hx hy
  have ff := pullFast p he fs
  exact tabZ_get (f := fun j => packed (D (p j))) (hs.comp p) ff (pullFast p he hd)
    (FastV.zip (hs.comp p) ff hx hy Prod.mk)

variable (w : Fin L → K × H)

theorem point_ok {P : ∀ i, Plan (K × H) L (m i) (s i)} (hs : Short n s) (fs : FastN n e s)
    (hp : PlanOK n e P) : KeysOK n e (fun i => point w (P i)) := by
  intro J p d j z he hj hz
  have hh := hs.comp p
  have ff := pullFast p he fs
  have zero : FastV (n ∘ p) d (fun u => (0 : Wrd (K × H) (s (p u)))) :=
    FastV.const hh ff 0
  have left := FastV.sub hh ff zero (FastV.map hh ff hz (chart w))
  have vo : FastV (n ∘ p) d (fun u => (P (p u)).offsets (j u)) := hp.offsets p j he hj
  have mask : FastV (n ∘ p) d (fun u => (P (p u)).masks (j u)) := hp.masks p j he hj
  have right := FastV.add hh ff (FastV.add hh ff zero vo) (FastV.zip hh ff mask hz (wing w))
  exact FastV.zip hh ff left right Prod.mk

omit [Fintype K] [Fintype H] [Fintype C] in
theorem translated {m s : ℕ} (P : Plan (K × H) L m s) (D : Job (K × H) E C s)
    (a : Wrd ((K × H) × (K × H)) s) (j : Fin m) (z : Wrd (K × Cube L) s) :
    packed D (point w P j z + a) = D.count (leftAt w (Prod.fst ∘ a) z)
      (rightAt w P (Prod.snd ∘ a) j z) := by
  unfold packed
  congr 1 <;> funext t <;> simp [point,leftAt,rightAt] <;> abel

theorem translates_ok (P : ∀ i, Plan (K × H) L (M ^ s i) (s i)) (D : ∀ i, Job (K × H) E C (s i))
    (hs : Short n s) (fs : FastN n e s) (hp : PlanOK n e P) (hd : JobOK n e D)
    (hl : ∀ i, load cap (P i).masks ≤ (M ^ s i) ^ 2 * B ^ s i)
    (h : LocalOK w E C cap B M T) :
    Translate.TranslatesOK n e (fun i => T ^ s i) (fun i => point w (P i)) (fun i => packed (D i)) := by
  intro J p d a he fa
  have hh := hs.comp p
  have ff := pullFast p he fs
  obtain ⟨out,ho,ha⟩ := h (fun j => P (p j)) (fun j => D (p j)) _ _ hh ff
    (hp.pull p he) (hd.pull p he) (FastV.map hh ff fa Prod.fst) (FastV.map hh ff fa Prod.snd)
    (fun j => hl (p j))
  refine ⟨out,ho,?_⟩
  simp only [translated]
  exact ha

variable [DecidableEq C] (h : Rates K H E C L cap B M T q r R) {S : Finset (Mask L)}

include h in
theorem scheme_plan (c : Scheme w S cap B) (hs : Short n s) (fs : FastN n e s) :
    ∃ env, Can n e (fun i => T ^ s i) env ∧
      PlanOK n env (fun i => plan w (design cap S c.ne (M ^ s i) (s i))) := by
  let m (i : I) := M ^ s i
  have pm : Poly n m := hs.pow M
  have fm : FastN n e m := FastN.pow (.const M) fs hs.slow
  obtain ⟨d,hd,hdm⟩ := code_ok cap S c.ne hs fs pm fm
  let env (i : I) := Val.pair (e i) (d i)
  have he : Fast n env e := Can.fst _ _
  obtain ⟨out,ho,hp⟩ := plan_ok w (fun i => design cap S c.ne (m i) (s i)) hs
    (he.comp fs) pm (he.comp fm) (hdm.pull id (Can.snd _ _))
  refine ⟨out,serial (keep (hd.le (fun i => h.fourth (s i)))) ?_,hp⟩
  apply ho.mono
  simp only [two_mul,mul_add]
  exact Within.add (.of_le fun i => h.square (s i))
    (Within.add (.of_le fun i => h.grid_sq (s i)) (.of_le fun i => h.grid_sq (s i)))

include h in
theorem complete (c : Scheme w S cap B) (loc : LocalOK w E C cap B M T)
    {b : ℕ} (hb : 32 * T ≤ b) : Oracle (K × H) E C b := by
  intro I n s e D hs fs hd
  let m (i : I) := M ^ s i
  let masks (i : I) := design cap S c.ne (m i) (s i)
  let P (i : I) := plan w (masks i)
  have hl (i : I) : load cap (P i).masks ≤ (M ^ s i)^2 * B^s i :=
    design_load cap S c.ne (m i) (s i) B c.sz c.row
  have den (i : I) := plan_density w (masks i)
    (fun j t => c.colWing _ (design_mem cap S c.ne (m i) (s i) j t)) c.colAll (h.size (s i))
  obtain ⟨d,cd,hp⟩ := scheme_plan w h c hs fs
  let env (i : I) := Val.pair (e i) (d i)
  have he : Fast n env e := Can.fst _ _
  have hp' : PlanOK n env P := hp.pull id (Can.snd _ _)
  have ans := translates_ok w P D hs (he.comp fs) hp' (hd.pull id he) hl loc
  let g (i : I) := 2 * 32 ^ s i
  have pg : Poly n g := (Poly.const 2).mul (hs.pow 32)
  have fg : FastN n env g := (FastN.const 2).mul ((FastN.const 32).pow (he.comp fs) hs.slow)
  obtain ⟨u,pu,hu⟩ := hd.bound
  have call := Translate.all_ok (t := fun i => T^s i) hs (he.comp fs) (hs.pow M)
    (FastN.pow (.const M) (he.comp fs) hs.slow) pg fg (fun _ => by unfold g; positivity)
    (fun i => h.full (s i)) (fun i => h.grid (s i)) (point_ok w hs (he.comp fs) hp') ans
    ⟨_,(hs.pow (card E)).mul (pu.mul pu),fun i => packed_bound (D i) (hu i)⟩ den
  have ht : Can n e (fun i => b ^ s i) (fun i => tabZ (packed (D i))) := by
    apply serial (keep (cd.le fun i => Nat.pow_le_pow_left
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 32)).trans hb) _))
    apply call.mono
    simp only [g,two_mul,add_mul,← mul_pow]
    exact Within.add (.of_le fun i => Nat.pow_le_pow_left hb (s i))
      (.of_le fun i => Nat.pow_le_pow_left hb (s i))
  exact ⟨_,keep ht,unpack hs (Fast.comp (Can.fst _ _) fs) (Can.snd _ _)⟩

end Boost.Offset
