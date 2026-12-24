/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Lock.Sites
import Submission.Paint.Roster

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell
open Turn Turn.Tilt Pocket Pocket.Placement

set_option maxHeartbeats 1500000

private theorem thinRows {R D : Type} [Fintype R] [Fintype D] (test : R × D → Prop)
    (k : ℕ) (h : ∀ r, card {y // test (r,y)} * k ≤ card D) :
    card {w // test w} * k ≤ card (R × D) := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_mul,
    Fintype.card_prod, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun r _ => ?_
  simpa only [Fintype.card_subtype, Finset.card_filter] using h r

private theorem thinImage {R D U I M : Type} [Fintype R] [Fintype D] [Nonempty D]
    [Fintype U] [Fintype I] [Fintype M] (row : R → I) (onto : Function.Surjective row)
    (tag : U → I) (project : R × D → U) (surj : Function.Surjective project)
    (key : R × D → M) (same : ∀ w, tag (project w) = row w.1)
    (inj : ∀ w v, key w = key v → project w = project v → w = v)
    (glue : ∀ w v : R × D, row w.1 = row v.1 →
      ∃ z, key z = key w ∧ project z = project v)
    (test : U → Prop) (k : ℕ) (h : ∀ r, card {y // test (project (r,y))} * k ≤ card D) :
    card {u // test u} * k ≤ card U := by
  rw [Fintype.card_subtype, Finset.card_filter, ← Fintype.sum_fiberwise tag,
    Finset.sum_mul, show card U = ∑ _ : U, (1 : ℕ) by simp,
    ← Fintype.sum_fiberwise tag (fun _ => (1 : ℕ))]
  refine Finset.sum_le_sum fun i _ => ?_
  let A := {r // row r = i}
  let V := {u // tag u = i}
  let unpack (w : A × D) : R × D := (w.1.val,w.2)
  let keys := Finset.univ.image (fun w => key (unpack w))
  let pack (w : A × D) : ↥keys × V :=
    (⟨key (unpack w), Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩⟩,
      ⟨project (unpack w), (same _).trans w.1.property⟩)
  have hi : Function.Injective pack := by
    intro w v he
    have eq := inj (unpack w) (unpack v) (congrArg (fun x => x.1.val) he)
      (congrArg (fun x => x.2.val) he)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (congrArg (@Prod.snd R D) eq)
  have hs : Function.Surjective pack := by
    rintro ⟨⟨m,hm⟩,⟨u,hu⟩⟩
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨v,rfl⟩ := surj u
    obtain ⟨z,hz,hv⟩ := glue (unpack w) v (w.1.property.trans ((same v).symm.trans hu).symm)
    have hz' : row z.1 = i := (same z).symm.trans ((congrArg tag hv).trans hu)
    exact ⟨(⟨z.1,hz'⟩,z.2), Prod.ext (Subtype.ext hz) (Subtype.ext hv)⟩
  let e := Equiv.ofBijective pack ⟨hi,hs⟩
  have hh := thinRows (fun w => test (project (unpack w))) k (fun r => h r.val)
  have eq : (∑ w : A × D, if test (project (unpack w)) then 1 else 0 : ℕ) =
      ∑ w : ↥keys × V, if test w.2.val then 1 else 0 :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [Fintype.card_subtype, Finset.card_filter, eq, Fintype.sum_prod_type,
    Fintype.card_congr e, Fintype.card_prod] at hh
  change (∑ _ : ↥keys, ∑ v : V, if test v.val then 1 else 0 : ℕ) * k ≤
    card ↥keys * card V at hh
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc] at hh
  obtain ⟨r,hr⟩ := onto i
  let w : A × D := (⟨r,hr⟩,Classical.arbitrary D)
  have hk : 0 < card ↥keys := Fintype.card_pos_iff.mpr ⟨(pack w).1⟩
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
    Nat.le_of_mul_le_mul_left hh hk

private theorem thinRotor {f d h t : ℕ} (P : Rotor f d h) (a : Septs h)
    (row : RBits f d → Septs t) (onto : Function.Surjective row) (delta : Septs t)
    (step : ∀ w, row (P.run a w).1 = delta + row w.1)
    (key : Body f d → Mid.Bits f)
    (inj : ∀ w v, key w = key v → view P a w = view P a v → w = v)
    (glue : ∀ w v : Body f d, row w.1 = row v.1 →
      ∃ z, key z = key w ∧ view P a z = view P a v)
    (pass : Septs t → Mid.Bits f → Prop) (k : ℕ)
    (small : ∀ i, card {y // pass i y} * k ≤ card (Mid.Bits f)) :
    card {u : P.compat a // pass (delta + row u.val.1) u.val.2} * k ≤ P.area a := by
  let back := P.run (-a)
  have undo (w) : P.run a (back w) = w := by rw [show back = P.run (-a) from rfl,
    ← P.add, add_neg_cancel, P.zero]
  have rev (w) : back (P.run a w) = w := by rw [show back = P.run (-a) from rfl,
    ← P.add, neg_add_cancel, P.zero]
  let project (w : Body f d) : P.compat a := ⟨view P a (back w),
    Finset.mem_image.mpr ⟨back w, Finset.mem_univ _, rfl⟩⟩
  have same (w : Body f d) : delta + row (back w).1 = row w.1 := by
    rw [← step, undo]
  rw [Rotor.area, ← Fintype.card_coe]
  refine thinImage row onto (fun u => delta + row u.val.1) project ?_
    (fun w => key (back w)) same ?_ ?_ (fun u => pass (delta + row u.val.1) u.val.2) k ?_
  · rintro ⟨u,hu⟩
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨P.run a w, Subtype.ext (congrArg (view P a) (rev w))⟩
  · intro w v hk hv
    have he := inj _ _ hk (congrArg Subtype.val hv)
    exact (undo w).symm.trans ((congrArg (P.run a) he).trans (undo v))
  · intro w v hr
    have he : row (back w).1 = row (back v).1 :=
      add_left_cancel ((same w).trans (hr.trans (same v).symm))
    obtain ⟨z,hz,hv⟩ := glue _ _ he
    exact ⟨P.run a z, (congrArg key (rev z)).trans hz,
      Subtype.ext ((congrArg (view P a) (rev z)).trans hv)⟩
  · intro r
    simp only [project,view,same,undo]
    exact small (row r)

variable {n tdim adim hdim drop t o : ℕ} {G H : Type} [AddCommGroup G] [AddCommGroup H]

theorem filterRoster (hc : Valid) (E : Septs hdim ≃+ Septs tdim × Septs adim)
    (F : Septs tdim → Form n)
    (Z : RBits (630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) (Nat.pair tdim (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n)) ≃ Septs tdim × X n)
    (L : Septs hdim →+ Shifts n) (pass : Septs tdim → Y n → Prop)
    (hpass : ∀ i, card {y // pass i y} * 2^drop ≤ card (Y n))
    (B : Board G H (630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) (Nat.pair tdim (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n)) hdim t o)
    (hrotor : B.rotor = (site hc n).buildRotor (f := 630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) (b := 1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n)
      E F Z (Equiv.refl _) L)
    (hsafe : ∀ u, pass (Z (B.word u).1).1 (B.word u).2) :
    ∃ inst : Paint.Roster B, @Paint.Thins _ _ _ _ _ _ _ _ _ B inst drop := by
  let tag (x : RBits (630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) (Nat.pair tdim (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n))) := (Z x).1
  let next (a : Septs hdim) (i : Septs tdim) := (E a).1 + i
  have step (a w) : tag (B.rotor.run a w).1 = next a (tag w.1) := by
    rw [hrotor]
    exact congrArg Prod.fst (Z.apply_symm_apply _)
  let inst : Paint.Roster B := {
    pass := fun w => pass (tag w.1) w.2
    seen := fun a w => pass (next a (tag w.1)) w.2
    view_eq := by intro a w; rw [step]; rfl
    safe := hsafe }
  refine ⟨inst, ?_, ?_⟩
  · exact thinRows (fun w => pass (tag w.1) w.2) (2^drop) fun r => hpass (tag r)
  · intro a
    have onto : Function.Surjective tag := by
      intro i
      exact ⟨Z.symm (i,0), by simp [tag]⟩
    refine thinRotor B.rotor a tag onto (E a).1 (step a)
      (fun w => trim hc (F (tag w.1)) (F (next a (tag w.1))) (L a) w.2) ?_ ?_
      pass (2^drop) hpass
    · rintro ⟨x,y⟩ ⟨z,v⟩ hm hv
      have hx : x = z := congrArg Prod.fst hv
      subst z
      rw [hrotor] at hv
      have hv' := congrArg Prod.snd hv
      exact Prod.ext rfl (Placement.recover hc (F (tag x)) (F (next a (tag x))) (L a)
        (Z x).2 y v hm hv')
    · rintro ⟨x,y⟩ ⟨z,v⟩ (he : tag x = tag z)
      obtain ⟨m,hm,hv⟩ := Placement.glue hc (F (tag z)) (F (next a (tag z))) (L a) (Z z).2 y v
      rw [hrotor]
      refine ⟨(z,m), ?_, Prod.ext rfl hv⟩
      simpa only [he] using hm

end Boost.Shell
