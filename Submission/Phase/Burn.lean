/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Tilt.Means
import Submission.Turn.Assemble
import Submission.Turn.Orbits

noncomputable section
open scoped Classical
open Fintype (card)
open Finset
namespace Boost.Phase
open Turn Turn.Tilt
open Mid (Bits)

set_option maxHeartbeats 1200000

variable {n gain hdim adim tdim r : ℕ}

private abbrev Cycle (u : Pos) := {f : Pos → ZMod 2 // ∀ p, f (p+u) = f p}

private theorem cycle_card (u : Pos) : card (Cycle u) = if u = 0 then 128 else 2 := by
  split_ifs with hu
  · subst u
    simp [Cycle, Fintype.card_subtype, Pos, ZMod.card]
  have const (f : Cycle u) (p : Pos) : f.val p = f.val 0 := by
    have reach : ∀ a b : Pos, a ≠ 0 → ∃ k : Fin 7, b = k.val • a := by decide +kernel
    obtain ⟨k,hk⟩ := reach u p hu
    have step (j : ℕ) : f.val (j • u) = f.val 0 := by
      induction j with
      | zero => simp
      | succ j ih => rw [succ_nsmul, f.property, ih]
    rw [hk, step]
  let e : Cycle u ≃ ZMod 2 := {
    toFun := fun f => f.val 0
    invFun := fun b => ⟨fun _ => b, fun _ => rfl⟩
    left_inv := fun f => Subtype.ext (funext fun p => (const f p).symm)
    right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, ZMod.card]

def Penalty (a : Shifts n) : ℕ := ∏ i, if a i = 0 then 128 else 2

theorem penalty_card (a : Shifts n) :
    card {v : Loc n → ZMod 2 // ∀ x, v (shift a x) = v x} = Penalty a := by
  let e : {v : Loc n → ZMod 2 // ∀ x, v (shift a x) = v x} ≃ (∀ i, Cycle (a i)) := {
    toFun := fun v i => ⟨fun p => v.val (i,p), fun p => v.property (i,p)⟩
    invFun := fun f => ⟨fun x => (f x.1).val x.2, fun x => (f x.1).property x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  simp only [cycle_card, Penalty]

theorem penalty_avg (n : ℕ) :
    (∑ a : Shifts n, (Penalty a : ℚ)) / (card (Shifts n) : ℚ) = 20^(250156376414658612369391272432266309553605493604229443214727253361473302370553405096101542041449486*n) := by
  let cost (u : Pos) : ℚ := if u = 0 then 128 else 2
  have localMean : (∑ u, cost u) / (card Pos : ℚ) = 20 := by
    have eq (u : Pos) : cost u = (if u = 0 then 126 else 0) + 2 := by
      by_cases hu : u = 0 <;> norm_num [cost, hu]
    simp_rw [eq]
    rw [sum_add_distrib, sum_const, card_univ, show card Pos = 7 by decide]
    norm_num
  simp only [Penalty, Nat.cast_prod, Nat.cast_ite, Nat.cast_ofNat]
  refine (prod_mean (fun _ : Fin (250156376414658612369391272432266309553605493604229443214727253361473302370553405096101542041449486*n) => cost)).trans ?_
  simp only [localMean, prod_const, card_univ, Fintype.card_fin]

theorem penalty_mean (n : ℕ) :
    (∑ a : Shifts n, (Penalty a : ℚ)) / (card (Shifts n) : ℚ) =
      2^(1751094634902610286585738907025864166875238455229606102503090773530313116593873835672710794290146402*n) * (5/32)^(250156376414658612369391272432266309553605493604229443214727253361473302370553405096101542041449486*n) := by
  rw [penalty_avg, show 1751094634902610286585738907025864166875238455229606102503090773530313116593873835672710794290146402*n = 7*(250156376414658612369391272432266309553605493604229443214727253361473302370553405096101542041449486*n) by omega, pow_mul (2:ℚ) 7, ← mul_pow]
  norm_num

theorem penalty_bound (hg : gain ≤ 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*n) (top : 7^hdim ≤ 2^(369256558630834195988606432647642447947738099670044075247575219594305759093736428934512438555780242*n)) :
    (7:ℚ)^hdim * ((∑ a : Shifts n, (Penalty a : ℚ)) / (card (Shifts n) : ℚ)) ≤
      2^(1751094634902610286585738907025864166875238455229606102503090773530313116593873835672710794290146402*n-gain) := by
  rw [penalty_avg]
  have ht : (7:ℚ)^hdim ≤ 2^(369256558630834195988606432647642447947738099670044075247575219594305759093736428934512438555780242*n) := by exact_mod_cast top
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < 2^gain by positivity)
  rw [← mul_assoc, ← pow_add, show gain+(1751094634902610286585738907025864166875238455229606102503090773530313116593873835672710794290146402*n-gain) = 7*(250156376414658612369391272432266309553605493604229443214727253361473302370553405096101542041449486*n) by omega, pow_mul (2:ℚ) 7]
  have step : (2:ℚ)^gain * 7^hdim ≤ (2^2)^(250156376414658612369391272432266309553605493604229443214727253361473302370553405096101542041449486*n) := by
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
    rw [← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine (mul_le_mul_of_nonneg_right step (by positivity)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

private theorem restricted {f b h : ℕ} (P : Rotor f b h) (pass : Body f b → Prop)
    (stable : ∀ d w, pass w → pass (P.run d w)) (cost : Septs h → ℕ)
    (fixed : ∀ d, card {w // P.run d w = w} ≤ cost d)
    (room : card {w // pass w} + (∑ d ∈ univ.erase 0, cost d) ≤ r * 7^h) :
    ∃ rep : Fin r → Body f b, ∀ w, pass w → ∃ i k, P.run k (rep i) = w := by
  let W := {w // pass w}
  let _ : AddAction (Septs h) W := {
    vadd := fun d w => ⟨P.run d w.val, stable d _ w.property⟩
    add_vadd := fun d e w => Subtype.ext (P.add d e w.val)
    zero_vadd := fun w => Subtype.ext (P.zero w.val) }
  let fixedFintype : ∀ d : Septs h, Fintype (AddAction.fixedBy W d) := fun _ => inferInstance
  have off (d : Septs h) : card (AddAction.fixedBy W d) ≤ cost d := by
    refine le_trans ?_ (fixed d)
    refine Fintype.card_le_of_injective (fun w => ⟨w.val.val, ?_⟩) ?_
    · exact congrArg Subtype.val (AddAction.mem_fixedBy.mp w.property)
    · exact fun _ _ he => Subtype.ext (Subtype.ext (congrArg
        (fun v : {w // P.run d w = w} => v.val) he))
  let rel := AddAction.orbitRel (Septs h) W
  have bound : card (Quotient rel) ≤ card (Fin r) := by
    rw [Fintype.card_fin]
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Septs h))
    rw [← AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup, septs_card,
      ← add_sum_erase _ _ (mem_univ 0)]
    refine (Nat.add_le_add ?_ (sum_le_sum fun d _ => off d)).trans room
    exact Fintype.card_le_of_injective (fun w => w.val) Subtype.val_injective
  obtain ⟨idx⟩ := Function.Embedding.nonempty_of_card_le bound
  refine ⟨Function.extend idx (fun q => q.out.val) (fun _ => 0), fun w hw => ?_⟩
  let q := Quotient.mk rel (⟨w, hw⟩ : W)
  refine ⟨idx q, ?_⟩
  rw [idx.injective.extend_apply]
  obtain ⟨k,hk⟩ := AddAction.mem_orbit_iff.mp (AddAction.orbitRel_apply.mp
    (Quotient.exact q.out_eq.symm))
  exact ⟨k, congrArg Subtype.val hk⟩

private abbrev Row (n t : ℕ) := RBits (630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) (Nat.pair t (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n))
private abbrev Cell (n t : ℕ) := Body (630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) (Nat.pair t (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n))

variable (hc : Valid) (E : Septs hdim ≃+ Septs tdim × Septs adim)
  (F : Septs tdim → Form n) (Z : Row n tdim ≃ Septs tdim × Bits (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n))
  (L : Septs hdim →+ Shifts n)

private def physical (w : Cell n tdim) : Loc n → ZMod 2 :=
  put hc (F (Z w.1).1) ((Z w.1).2, w.2)

private theorem physical_inj : Function.Injective (fun w : Cell n tdim =>
    ((Z w.1).1, physical hc F Z w)) := by
  let decode (z : Septs tdim × (Loc n → ZMod 2)) : Cell n tdim :=
    let v := get hc (F z.1) z.2
    (Z.symm (z.1,v.1),v.2)
  have inv (s : Form n) (v : Word n) : get hc s (put hc s v) = v := by
    have hz : (fun x : {x // ¬ mask s x} => put hc s v x.val) = addrZ hc s v.1 :=
      funext fun x => dif_neg x.property
    have hy : (fun x : {x // mask s x} => put hc s v x.val) = addrY hc s v.2 :=
      funext fun x => dif_pos x.property
    simp [Turn.Tilt.get,hz,hy]
  apply Function.LeftInverse.injective (g := decode)
  intro w
  simp only [decode, physical, inv, Prod.mk.eta, Equiv.symm_apply_apply]

local notation "P" => Wheel.Sites.Site.buildRotor (f := 630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) (b := 1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n)
  (site hc n) E F Z (Equiv.refl _) L

private theorem physical_run (d : Septs hdim) (w : Cell n tdim) (x : Loc n) :
    physical hc F Z ((P).run d w) x = physical hc F Z w (shift (L d) x) := by
  let i := (Z w.1).1
  let j := (E d).1 + i
  have hrun : Z ((P).run d w).1 = (j, (move hc (F i) (F j) (L d) ((Z w.1).2,w.2)).1) :=
    Z.apply_symm_apply _
  simp only [physical, hrun]
  exact put_get hc (F j) (fun y => physical hc F Z w (shift (L d) y)) x

theorem fixed_penalty (d : Septs hdim) :
    card {w // (P).run d w = w} ≤ 7^tdim * Penalty (L d) := by
  let V := {v : Loc n → ZMod 2 // ∀ x, v (shift (L d) x) = v x}
  let embed (w : {w // (P).run d w = w}) : Septs tdim × V :=
    ((Z w.val.1).1, ⟨physical hc F Z w.val, fun x => by
      rw [← physical_run hc E F Z L d w.val x, w.property]⟩)
  rw [← septs_card, ← penalty_card, ← Fintype.card_prod]
  refine Fintype.card_le_of_injective embed ?_
  intro u v he
  exact Subtype.ext (physical_inj hc F Z (congrArg (fun z : Septs tdim × V => (z.1,z.2.val)) he))

theorem burn (pass : Cell n tdim → Prop)
    (stable : ∀ d w, pass w → pass ((P).run d w))
    (few : card {w // pass w} ≤ 7^tdim * 2^(1751094634902610286585738907025864166875238455229606102503090773530313116593873835672710794290146402*n-gain))
    (off : (∑ d ∈ univ.erase 0, Penalty (L d)) ≤ 2^(1751094634902610286585738907025864166875238455229606102503090773530313116593873835672710794290146402*n-gain+6))
    (room : 7^tdim * 2^(1751094634902610286585738907025864166875238455229606102503090773530313116593873835672710794290146402*n-gain+7) ≤ r * 7^hdim) :
    ∃ rep : Fin r → Cell n tdim, ∀ w, pass w → ∃ i k, (P).run k (rep i) = w := by
  refine restricted P pass stable _ (fixed_penalty hc E F Z L) ?_
  rw [← mul_sum]
  refine (Nat.add_le_add few (Nat.mul_le_mul_left _ off)).trans (le_trans ?_ room)
  rw [← mul_add, pow_add 2 _ 6, pow_add 2 _ 7]
  exact Nat.mul_le_mul_left _ (by omega)

end Boost.Phase
