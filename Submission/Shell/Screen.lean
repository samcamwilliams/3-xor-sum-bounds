/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Records

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell.RowsOf
open Joint Offset Tensor Turn Pocket Packing
open Mid (Bits)

variable {G E : Type} [AddCommGroup G] [AddCommGroup E]
  {f d h t o J s b p a c : ℕ} [Fact p.Prime] (B : Board G E f d h t o)
  (L : Flag h J) (b : ℕ) (A : Point G E ≃+ Vec p a)
  (D : Jobs G E (Vec p c) s) (M : Rows p (c*s) (a*s))

def encode (x : Trip G E s) := Packing.unpack (A ∘ x)

theorem encode_sub (x y : Trip G E s) : encode A (x-y) = encode A x - encode A y := by
  funext i
  simp only [encode,Packing.unpack,Function.comp_apply,Pi.sub_apply,map_sub]

theorem encode_inj : Function.Injective (encode (s := s) A) := by
  intro x y eq
  have he := congrArg Bridge.pack eq
  simp only [encode,pack_unpack] at he
  exact funext fun j => A.injective (congrFun he j)

def shear : Trip G E s →+ Wrd (Vec p c) s where
  toFun u := Bridge.pack (push M (encode A u))
  map_zero' := by
    have hz : encode A (0 : Trip G E s) = 0 := by
      funext i; simp [encode,Packing.unpack]
    rw [hz,show push M 0 = 0 by simpa using BasisSearch.push_sub M 0 0]
    rfl
  map_add' u v := by
    have add : encode A (u+v) = encode A u + encode A v := by
      funext i; simp [encode,Packing.unpack]
    rw [add,BasisSearch.push_add]; rfl

variable [Fintype G] [Fintype E]

def screen : Pass (X L b s E f d) (Y B L b s) (Z B L b s) p (a*s) (c*s) where
  left := xl B
  right := xr B
  kl := kl B
  kr := kr B
  vl y := Packing.unpack ((D 0).f (fun j => (lhs B (y.1.val j) (y.2.val j)).1)
    (fun j => (lhs B (y.1.val j) (y.2.val j)).2))
  vr z := Packing.unpack ((D (fun j => (B.R (z.2.val j).1.1).2)).tag
    (fun j => (B.R (z.2.val j).1.1).1) - (D 0).g
    (fun j => B.see (z.1.val j) (z.2.val j).1) (fun j => (z.2.val j).2))
  dl y := encode A fun j => ld B (y.1.val j) (y.2.val j)
  dr z := encode A fun j => rd B (z.1.val j) (z.2.val j)
  key _ := rfl
  inj := inj B
  glue := glue B

variable {L b}

def recv (x : X L b s E f d) : Trip G E s := B.pt ∘ x.2.1
def donor (x : X L b s E f d) : Trip G E s := fun j => B.pt (B.rotor.run (x.1.val j) (x.2.1 j))
def good (x : X L b s E f d) : Prop := ∀ j, B.mark (x.1.val j) (x.2.1 j)

abbrev test (x : X L b s E f d) : Prop :=
  let R := screen B L b A D
  R.dl (R.left x) ≠ R.dr (R.right x) ∧
    push M (R.dl (R.left x) - R.dr (R.right x)) = R.vl (R.left x) - R.vr (R.right x)

theorem test_iff (x : X L b s E f d) (hx : good B x) :
    test B A D M x ↔ equal D (shear A M) (recv B x) (donor B x) x.2.2 := by
  let R := screen B L b A D
  have diff : R.dl (R.left x) - R.dr (R.right x) = encode A (recv B x - donor B x) := by
    simp only [R,screen,xl,xr,←encode_sub]
    apply congrArg (encode A)
    funext j
    exact delta B _ _ _
  have hn : R.dl (R.left x) ≠ R.dr (R.right x) := by
    intro h
    rw [h,sub_self,encode_sub,eq_comm,sub_eq_zero] at diff
    have he := encode_inj A diff
    apply x.1.property.1
    funext j
    have g := (hx j).2
    change B.loc (donor B x j) = ((B.loc (recv B x j)).1,x.1.val j + (B.loc (recv B x j)).2) at g
    rw [←he] at g
    exact (add_right_cancel ((congrArg Prod.snd g).symm.trans (zero_add _).symm))
  have vl : Bridge.pack (R.vl (R.left x)) = (D 0).f (xAt (donor B x)) (τAt (donor B x) + x.2.2) := by
    simp only [R,screen,xl,pack_unpack,access]; rfl
  have vr : Bridge.pack (R.vr (R.right x)) =
      (D (τAt (recv B x))).tag (xAt (recv B x) + yAt (recv B x)) - (D 0).g (yAt (donor B x)) x.2.2 := by
    have sum : xAt (recv B x) + yAt (recv B x) = fun j => (B.R (x.2.1 j).1).1 := by
      funext j; exact sub_add_cancel _ _
    have hy : yAt (donor B x) = fun j => B.see (x.1.val j) (view B.rotor (x.1.val j) (x.2.1 j)) :=
      funext fun j => B.seen _ _
    rw [sum,hy]
    simp only [R,screen,xr,sendR,pack_unpack]; rfl
  have sub (y z : Vec p (c*s)) : Bridge.pack (y-z) = Bridge.pack y - Bridge.pack z := rfl
  change (R.dl (R.left x) ≠ R.dr (R.right x) ∧ push M _ = _) ↔ _
  rw [and_iff_right hn,diff,← Bridge.pack_inj.eq_iff,sub,vl,vr]
  change shear A M (recv B x - donor B x) = _ ↔ _
  rw [map_sub,equal,target]
  constructor <;> intro eq <;> linear_combination (norm := abel) -eq

def hitsKey (x : X L b s E f d) := Radix.code (recv B x)
def hitsWeight (x : X L b s E f d) : ℤ :=
  if good B x then boxFun L.C (b*s) x.1.val * weight D (donor B x) x.2.2 else 0

variable (L b)

set_option maxHeartbeats 1600000 in
theorem hits_sum (u : Trip G E s) :
    (∑ x : (screen B L b A D).hits M,
      if hitsKey B x.val = Radix.code u then hitsWeight B D x.val else 0) =
      corr B D (shear A M) L b u := by
  refine Eq.trans ?_ (Eq.trans (Joint.Correct.sub_sum (test (L := L) (b := b) B A D M)
    (fun x => if hitsKey B x = Radix.code u then hitsWeight B D x else 0)) ?_)
  · apply Fintype.sum_equiv (Equiv.refl _); intro x; rfl
  unfold corr
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type,Finset.sum_eq_single (B.word ∘ u)]
  · have he (w : Wrd E s) : recv B (L := L) (b := b) (a,B.word ∘ u,w) = u := by
      funext j; exact B.pt_word _
    by_cases hm : ∀ j, B.mark (a.val j) (B.word (u j))
    · rw [if_pos hm,Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hg : good B (a,B.word ∘ u,w) := hm
      rw [hitsKey,he,if_pos rfl,hitsWeight,if_pos hg,term,mul_ite,mul_zero]
      exact if_congr ((test_iff B A D M _ hg).trans (by rw [he]; exact Iff.rfl)) rfl rfl
    · rw [if_neg hm]
      apply Finset.sum_eq_zero
      intro w _
      have hg : ¬good B (a,B.word ∘ u,w) := hm
      simp [hitsWeight,hg]
  · intro z _ hz
    apply Finset.sum_eq_zero
    intro w _
    have hn : ¬(hitsKey B (a,z,w) = Radix.code u ∧ good B (a,z,w)) := by
      rintro ⟨eq,hg⟩
      apply hz
      have hu := Radix.code_injective eq
      rw [←hu]
      exact funext fun j => (hg j).1.symm
    unfold hitsWeight
    split_ifs <;> first | rfl | exact (hn ⟨by assumption,by assumption⟩).elim
  · simp

end Boost.Shell.RowsOf
