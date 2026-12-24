/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Paint.Visit

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Paint
open Joint Offset Tensor Shell Turn Pocket Strip RowsOf
open Mid (Bits)
open Mid.FrameBuild (bits_card)

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1400000

structure Tariff (p l c γ γ' χ P T W Ω : ℕ) : Prop where
  first : χ ≤ Ω
  second : p^l*(γ*P*p^l) ≤ Ω
  third : p^l*W*γ' ≤ Ω
  left : 2^c*(4^l*(3*Ω)) ≤ p^(2*l)*(p^c*T)
  right : 4^l*(3*Ω)*P ≤ p^(2*l)*W*T

variable {p l c γ γ' χ P T W Ω s : ℕ}

theorem Tariff.bill (H : Tariff p l c γ γ' χ P T W Ω) (hp : 0 < p) (hw : 0 < W) (hs : 0 < s)
    (x y h k : ℕ) (hx : x ≤ χ^s) (hy : y ≤ γ'^s)
    (hxy : p^(2*(l*s))*(h+W^s*k) ≤ 4^(l*s)*(x+p^(l*s)*(γ*P*p^l)^s+p^(l*s)*W^s*y)) :
    2^(c*s)*h ≤ p^(c*s)*T^s ∧ k*P^s ≤ T^s := by
  have A := hx.trans (Nat.pow_le_pow_left H.first _)
  have B := Nat.pow_le_pow_left H.second s
  have C := Nat.pow_le_pow_left H.third s
  rw [mul_pow,← pow_mul] at B
  rw [mul_pow,mul_pow,← pow_mul] at C
  have E := Nat.add_le_add (Nat.add_le_add A B) ((Nat.mul_le_mul_left _ hy).trans C)
  have E' : Ω^s + Ω^s + Ω^s ≤ (3*Ω)^s := by
    rw [mul_pow,show Ω^s + Ω^s + Ω^s = 3*Ω^s by ring]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow hs.ne' _)
  have bound := hxy.trans (Nat.mul_le_mul_left _ (E.trans E'))
  rw [← mul_assoc 2, pow_mul p (2*l),pow_mul 4 l,← mul_pow] at bound
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (pow_pos (pow_pos hp (2*l)) s)
    have ht := Nat.pow_le_pow_left H.left s
    rw [mul_pow,← pow_mul 2,mul_pow (p^(2*l)),mul_pow (p^c),← pow_mul p c] at ht
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.le_add_right h _)).trans bound)).trans ht
  · apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.mul_pos (pow_pos hp (2*l)) hw) s)
    have ht := Nat.pow_le_pow_left H.right s
    rw [mul_pow,mul_pow (p^(2*l)*W),mul_pow (p^(2*l))] at ht
    rw [mul_pow,← mul_assoc,mul_assoc ((p^(2*l))^s) (W^s) k]
    exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans bound)).trans ht

variable {G E C : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup C]
  [Fintype G] [Fintype E] [Fintype C] {a f d h t o J b : ℕ} [Fact p.Prime]
  (B : Board G (E × Vec p l) f d h t o) (K : G × E × Vec p l → RBits f d)
  (L : Flag h J) (b : ℕ) (A : (G × E) ≃+ Vec p a) (D : Jobs G E (Vec p l × C) s)

theorem keys_count : card (Keys B L b s) =
    ∑ x : Off L b s, ∏ j, B.rotor.area (x.val j) := by
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro x _
  let U := fun j => B.rotor.compat (x.val j)
  let e : {w : Wrd (Body f d) s // ∀ j, w j ∈ U j} ≃ (∀ j, ↥(U j)) :=
    ⟨fun w j => ⟨w.val j,w.property j⟩,fun y => ⟨fun j => (y j).val,fun j => (y j).property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_pi]
  simp only [U,Fintype.card_coe,Rotor.area]

variable [Roster B] {drop : ℕ}

theorem tests_count {δ : ℕ} (thin : Thins B drop) (bound : card (Off L b s) ≤ δ^s) :
    card (Trials B K L b s) ≤ (δ*(card (Body f d) / 2^drop * card E))^s := by
  let encode : Trials B K L b s → Off L b s × Wrd {w // SelectedSource B w} s × Wrd E s :=
    fun x => (x.val.1,fun j => ⟨after B K x.val j,x.property j⟩,x.val.2.2)
  have inj : Function.Injective encode := by
    intro x y eq
    have ha := congrArg Prod.fst eq
    change x.val.1 = y.val.1 at ha
    refine Subtype.ext (Prod.ext ha (Prod.ext (Subtype.ext ?_) (congrArg (fun z => z.2.2) eq)))
    funext j
    have he : after B K x.val j = after B K y.val j := congrArg (fun z => (z.2.1 j).val) eq
    unfold after at he
    rw [ha] at he
    have hr := congrArg (B.rotor.run (-y.val.1.val j)) he
    rwa [← B.rotor.add,← B.rotor.add,neg_add_cancel,B.rotor.zero,B.rotor.zero] at hr
  apply (Fintype.card_le_of_injective encode inj).trans
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_fin,mul_pow,mul_pow]
  exact Nat.mul_le_mul bound (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left ((Nat.le_div_iff_mul_le (by positivity)).mpr thin.body) _))

theorem singles_count {δ bits : ℕ} (thin : Thins B drop) (hdro : drop ≤ bits)
    (bound : (∑ x : Off L b s, ∏ j, B.rotor.area (x.val j)) ≤ (δ*2^bits)^s) :
    card (Singles B L b s) ≤ (δ*2^(bits-drop))^s := by
  let Z (x : Off L b s) (j : Fin s) := {w : B.rotor.compat (x.val j) // Sieve B (x.val j) w.val}
  let e : Singles B L b s ≃ (Σ x : Off L b s, ∀ j, Z x j) :=
    ⟨fun z => ⟨z.val.1,fun j => ⟨⟨z.val.2.val j,z.val.2.property j⟩,z.property j⟩⟩,
      fun z => ⟨⟨z.1,fun j => (z.2 j).val.val,fun j => (z.2 j).val.property⟩,fun j => (z.2 j).property⟩,
      fun _ => rfl,fun _ => rfl⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2^drop)^s by positivity)
  rw [← mul_pow,mul_assoc,← pow_add,Nat.sub_add_cancel hdro]
  apply le_trans _ bound
  rw [Fintype.card_congr e,Fintype.card_sigma,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  rw [Fintype.card_pi]
  have hp := Finset.prod_le_prod' (s := Finset.univ) fun j _ => thin.thin (x.val j)
  rwa [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hp

theorem selected_size (H : Tariff p l c γ γ' χ (card E) T W Ω) (hw : 0 < W)
    (hx : card (Trials B K L b s) ≤ χ^s) (hy : card (Singles B L b s) ≤ γ'^s)
    (M : Rows p (l*s) (a*s+1)) (hM : let Q := contest B K L b A D
      p^(2*(l*s))*(Q.pairs M+W^s*Q.singles M) ≤
      4^(l*s)*(card (Trials B K L b s)+p^(l*s)*(γ*card E*p^l)^s+p^(l*s)*W^s*card (Singles B L b s))) :
    2^(c*s)*card {x : X L b s (E × Vec p l) f d // eligible B K D (encoded A M) x} ≤ p^(c*s)*T^s ∧
    card {z : Keys B L b s // okKey B K D (encoded A M) z} * (card E)^s ≤ T^s := by
  by_cases hs : 0 < s
  · have h₁ := H.bill (Fact.out (p := p.Prime)).pos hw hs _ _ _ _ hx hy hM
    exact ⟨(Nat.mul_le_mul_left _ (card_eligible L b B K A D M)).trans h₁.1,
      (Nat.mul_le_mul_right _ (card_solo L b B K A D M)).trans h₁.2⟩
  · have h₀ : s = 0 := by omega
    subst s
    haveI : IsEmpty (Off L b 0) := ⟨fun x => x.property.1 (Subsingleton.elim _ _)⟩
    simp [X,Keys,RowsOf.Side]

end Boost.Paint
