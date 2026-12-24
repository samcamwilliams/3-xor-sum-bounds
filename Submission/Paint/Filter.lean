/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Paint.Sweep
import Submission.Paint.Film

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Paint
open Joint Offset Tensor Shell Turn Pocket Strip RowsOf
open Mid (Bits)

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

variable {G E U C I : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C]
  [Fintype G] [Fintype E] [Fintype U] [Fintype C]
  {p a l c m f d h t o J b s : ℕ} [Fact p.Prime] {L : Flag h J}
  (B : Board G (E × U) f d h t o) (K : G × E × U → RBits f d)
  (D : Jobs G E (U × C) s) (T : Tint G E U s)

def lead (y : Y B L b s) := fun i => lhs B (y.1.val i) (y.2.val i)
def follow (z : Z B L b s) := fun i => B.see (z.1.val i) (z.2.val i).1

def activeL (y : Y B L b s) := let v := lead B y
  snd (snd v) = red D T (fst v) (fst (snd v))

variable [Roster B]

def activeR (z : Z B L b s) := let w := fun i => (z.2.val i).2
  (selected D T B K (fun i => (z.2.val i).1) ∧ (∀ i, Sieve B (z.1.val i) (z.2.val i).1)) ∧
    snd w = blue D T (follow B z) (fst w)

def eligible (x : X L b s (E × U) f d) := activeL B D T (xl B x) ∧ activeR B K D T (xr B x)

omit [Roster B] in
theorem activeL_iff (x : X L b s (E × U) f d) : activeL B D T (xl B x) ↔
    snd (τAt (donor B x) + x.2.2) = red D T (xAt (donor B x)) (fst (τAt (donor B x) + x.2.2)) := by
  have he : lead B (xl B x) = join (xAt (donor B x)) (τAt (donor B x) + x.2.2) :=
    funext fun i => access B _ _ _
  unfold activeL; rw [he]; rfl

theorem activeR_iff (x : X L b s (E × U) f d) : activeR B K D T (xr B x) ↔
    (selected D T B K x.2.1 ∧ passes B (fun i => B.rotor.run (x.1.val i) (x.2.1 i))) ∧
    snd x.2.2 = blue D T (yAt (donor B x)) (fst x.2.2) := by
  have hy : follow B (xr B x) = yAt (donor B x) := funext fun i => (B.seen _ _).symm
  unfold activeR; rw [hy]
  exact and_congr (and_congr Iff.rfl (forall_congr' fun i => Roster.view_eq (B := B) _ _)) Iff.rfl

omit [Roster B] in
theorem total_receiver (x : X L b s (E × U) f d) :
    xAt (recv B x) + yAt (recv B x) = fst (arrival B x.2.1) := by
  funext j; exact sub_add_cancel _ _

def reduced (B : Board G (E × U) f d h t o) [Roster B] (K : G × E × U → RBits f d) (L : Flag h J) (b : ℕ)
    (A : Point G (E × U) ≃+ Vec p m) (D : Jobs G E (U × Vec p c) s) (T : Tint G E U s) :
    Pass {x : X L b s (E × U) f d // eligible B K D T x}
      {y : Y B L b s // activeL B D T y} {z : Z B L b s // activeR B K D T z} p (m*s) (c*s) := by
  let P := screen B L b A (film D T)
  exact {
    left := fun x => ⟨xl B x.val,x.property.1⟩
    right := fun x => ⟨xr B x.val,x.property.2⟩
    kl := fun y => P.kl y.val
    kr := fun z => P.kr z.val
    vl := fun y => P.vl y.val
    vr := fun z => P.vr z.val
    dl := fun y => P.dl y.val
    dr := fun z => P.dr z.val
    key := fun _ => rfl
    inj := fun _ _ l r => Subtype.ext (RowsOf.inj B _ _ (congrArg Subtype.val l) (congrArg Subtype.val r))
    glue := by
      intro y z eq
      obtain ⟨x,hx,hz⟩ := RowsOf.glue B y.val z.val eq
      exact ⟨⟨x,by unfold eligible; rw [hx,hz]; exact ⟨y.property,z.property⟩⟩,Subtype.ext hx,Subtype.ext hz⟩ }

theorem marked_passes (a : Septs h) (w : Body f d) (hw : B.mark a w) :
    SelectedSource B (B.rotor.run a w) := by
  have eq : B.word (B.pt (B.rotor.run a w)) = B.rotor.run a w := by
    unfold Board.word
    rw [hw.2]
    exact (B.rotor.add _ _ _).trans (congrArg (B.rotor.run a) hw.1)
  exact eq ▸ (show SelectedSource B (B.word (B.pt (B.rotor.run a w))) from Roster.safe (B := B) _)

theorem reduced_sum (hc : Canonical B K) (L : Flag h J) (b : ℕ) (A : Point G (E × U) ≃+ Vec p m)
    (D : Jobs G E (U × Vec p c) s) (T : Tint G E U s) (M : Rows p (c*s) (m*s))
    (u : Trip G (E × U) s) (hu : wanted D T u) :
    (∑ x : (reduced B K L b A D T).hits M,
      if hitsKey B x.val.val = Radix.code u then hitsWeight B (film D T) x.val.val else 0) =
      corr B (film D T) (shear A M) L b u := by
  rw [← hits_sum]
  let g : (reduced B K L b A D T).hits M → (screen B L b A (film D T)).hits M :=
    fun x => ⟨x.val.val,x.property⟩
  have hi : Function.Injective g := by
    intro x y eq
    have h : (g x).val = (g y).val := congrArg Subtype.val eq
    exact Subtype.ext (Subtype.ext h)
  apply Fintype.sum_of_injective g hi
  swap; · intro x; rfl
  intro x hn
  by_cases hk : hitsKey B x.val = Radix.code u
  swap; · exact if_neg hk
  rw [if_pos hk,hitsWeight]
  by_cases hg : good B x.val
  swap; · exact if_neg hg
  rw [if_pos hg]
  have hr : recv B x.val = u := Radix.code_injective hk
  have hsel : selected D T B K x.val.2.1 := by
    refine ⟨fun j => ?_,?_⟩
    · have he := hc (recv B x.val j)
      change (B.word (B.pt _)).1 = K (B.R (B.word (B.pt _)).1) at he
      rw [(hg j).1] at he
      exact he
    · rw [←hr] at hu
      unfold wanted at hu
      rw [total_receiver] at hu
      exact hu
  have no : ¬eligible B K D T x.val := fun hx => hn ⟨⟨⟨x.val,hx⟩,x.property⟩,rfl⟩
  have hp : passes B (fun i => B.rotor.run (x.val.1.val i) (x.val.2.1 i)) :=
    fun i => marked_passes B _ _ (hg i)
  rw [eligible,activeL_iff,activeR_iff,and_iff_right hsel,and_iff_right hp] at no
  unfold weight
  simp only [film,sub_zero]
  rcases not_and_or.mp no with h|h <;> simp [h]

end Boost.Paint
