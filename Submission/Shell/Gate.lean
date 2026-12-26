/- Revised for the localized price bound. See BREAK.md. -/
/- Modified 2026-12-20 by Jerry Jiaheng Chen (@CubeJerry) with Google Antigravity
   for a 248 ppm row bias and tangent-ray repricing. See PROOF.md. -/
/- Modified for the two-sided tilt and the 1.818989614 bound. See PROOF.md. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Plans
import Submission.Curve.Rank

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell
open Offset Curve

private theorem rotate {A B C X I : Type} [Fintype I] {r : ℕ}
    {T : A → B → C → ℤ} (ht : PowerCheap T r) (g : X → I → C) (w : X → I → ℤ) :
    PowerCheap (fun x a b => ∑ i, w x i * T a b (g x i)) r := by
  obtain ⟨s,hs,D,hD,α,β,γ,he⟩ := ht
  refine ⟨s,hs,D,hD,fun j x => ∑ p : Fin s → I,
    (∏ t, w (x t) (p t)) * γ (fun t => g (x t) (p t)) j, α, fun b j => β j b, ?_⟩
  intro x a b
  simp only at he ⊢
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_left_comm (D : ℤ), ← he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

private theorem swapScale {A B C : Type} {r m : ℕ} {T : A → B → C → ℤ}
    (hm : 0 < m) (ht : PowerCheap (fun a c b => (m : ℤ) * T a b c) r) :
    PowerCheap T r := by
  obtain ⟨s,hs,D,hD,α,β,γ,he⟩ := ht
  refine ⟨s,hs,D * m ^ s, Nat.mul_pos hD (pow_pos hm _), α, fun j b => γ b j,
    fun c j => β j c, ?_⟩
  intro a b c
  simp only
  have h := he a c b
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h
  rw [Nat.cast_mul,Nat.cast_pow,mul_assoc,← h]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

private theorem map_rank {A B C X Y Z : Type} {r : ℕ}
    {T : A → B → C → ℤ} (ht : PowerCheap T r) (f : X → A) (g : Y → B) (h : Z → C) :
    PowerCheap (fun x y z => T (f x) (g y) (h z)) r := by
  obtain ⟨s,hs,D,hD,α,β,γ,he⟩ := ht
  exact ⟨s,hs,D,hD,fun i x => α i (f ∘ x),fun i y => β i (g ∘ y),
    fun z => γ (h ∘ z),fun x y z => he (f ∘ x) (g ∘ y) (h ∘ z)⟩

private theorem word_add {E : Type} [AddCommGroup E] {j : ℕ} (k : ℕ)
    (ha : Cheap (fun x y z : E => if x+y=z then 1 else 0) j) :
    Cheap (fun x y z : Wrd E k => if x+y=z then 1 else 0) (j^k) := by
  have he (x y z : Wrd E k) : (∏ t, if x t + y t = z t then (1 : ℤ) else 0) =
      if x + y = z then 1 else 0 := by
    rw [Fintype.prod_ite_zero, Finset.prod_const_one]
    by_cases h : ∀ i, x i + y i = z i <;> simp [funext_iff, h]
  simpa only [he] using ha.pow k

private theorem interpolate {E : Type} [Fintype E] [AddCommGroup E] {j d k : ℕ}
    (α β : Fin j → Wrd E k → ℤ) (γ : Wrd E k → Fin j → ℤ)
    (h : ∀ a b t, (∑ e, γ t e * (α e a * β e b)) =
      (d : ℤ) * (if a+b=t then 1 else 0)) (a b : Wrd E k) (F : Wrd E k → ℤ) :
    (∑ e, α e a * (β e (-b) * ∑ t, F t * γ t e)) = (d : ℤ) * F (a-b) := by
  have aux (u v p q : ℤ) : u * (v * (p * q)) = p * (q * (u * v)) := by ac_rfl
  simp_rw [Finset.mul_sum, aux]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h]
  simp [mul_ite,sub_eq_add_neg,mul_comm]

private theorem pack_labels {O L : Type} [Fintype O] [Fintype L] [Nonempty L]
    {q : ℕ} (hq : 0 < q) (label : O → L) :
    ∃ (code : O ↪ Fin (card O / q + card L) × Fin q)
      (tag : Fin (card O / q + card L) → L), ∀ o, tag (code o).1 = label o := by
  let fiber (a : L) := {o // label o = a}
  let blocks (a : L) := Fin (card (fiber a) / q + 1)
  have hsum : ∑ a, card (fiber a) = card O := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv label)
  have hdiv : (∑ a, card (fiber a) / q) ≤ card O / q := by
    apply (Nat.le_div_iff_mul_le hq).2
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum (fun a _ => Nat.div_mul_le_self (card (fiber a)) q)).trans hsum.le
  obtain ⟨pack⟩ : Nonempty (Sigma blocks ↪ Fin (card O / q + card L)) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_sigma, blocks, Fintype.card_fin, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    exact Nat.add_le_add_right hdiv _
  have hwidth (a : L) : Nonempty (fiber a ↪ blocks a × Fin q) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact (Nat.lt_mul_div_succ _ hq).le
  let embed := Function.Embedding.sigmaMap (β := fiber) (β' := fun a => blocks a × Fin q)
    (Function.Embedding.refl L) (fun a => Classical.choice (hwidth a))
  let split := (Equiv.sigmaFiberEquiv label).symm.toEmbedding.trans
    (embed.trans (Equiv.sigmaProdDistrib blocks (Fin q)).symm.toEmbedding)
  let code := split.trans (pack.prodMap (Function.Embedding.refl (Fin q)))
  let pad := fun _ : Fin (card O / q + card L) => Classical.arbitrary L
  exact ⟨code, Function.extend pack Sigma.fst pad,
    fun o => pack.injective.extend_apply Sigma.fst pad (split o).1⟩

private theorem contract {X Y Q J I L R : Type} [Fintype I] [Fintype J] {r : ℕ}
    {D : X → Y → Q → J → Unit → I → ℤ} (raw : PowerCheap (ribbon (V := Unit) D) r)
    (a : L → X) (b : R → Y) (u : L → I → ℤ) (α : J → L → ℤ) (β : J → R → ℤ) :
    PowerCheap (fun (x : L) (o : I × Q) (y : R) => u x o.1 *
      ∑ e, α e x * (β e y * D (a x) (b y) o.2 e () o.1)) r := by
  have right := rotate raw (fun y e => (b y,e,(),())) (fun y e => β e y)
  have output := rotate right (fun (o : I × Q) (_ : Unit) => (o,(),())) (fun _ _ => 1)
  have left := rotate output (fun x (p : I × J) => ((p.1,a x),p.2))
    (fun x p => u x p.1 * α p.2 x)
  convert left using 1
  funext x o y
  rw [Fintype.sum_prod_type, Finset.sum_eq_single o.1]
  · simp [ribbon,mul_ite,Finset.mul_sum,mul_assoc]
  · intro i _ hne
    simp [ribbon,hne]
  · simp

variable {G E C O A X : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup C]
  [Fintype G] [Fintype E] [Fintype O] [Nonempty O]
  [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
  {N k r j m : ℕ}

set_option maxHeartbeats 1000000 in
private theorem uncolored_rank (placed : Aim) (P : Trip G E k → O → Prop)
    (split : G ≃ A × X)
    (lock : ∀ u v o, P u o → P v o → ∀ i, (split (u i).1.1).1 = (split (v i).1.1).1)
    {q : ℕ} (hq : 0 < q) (hN : 2 ≤ N) (hr : N^161406065776692199916864644611770471094663599439063095470356746461688400874059582971365152469 < r)
    (hx : card X ^ k ≤ N^22233327418603946891442730477740229491930849396293681724294744996403448047201406157479557243) (hy : card G ^ k ≤ N^63074310654690175627411814203544013218766119940562793163253613683546799871976666619873798088)
    (ho : q ≤ N^119841867663015052917606650032193869977095620775505915141136468556112761873238745682026221738) (he : j^k ≤ N^53358477992112415795824244586658227238416616164783606870278614703806896562487324091372727172) (hi : card O / q + card A ^ k ≤ N^40840983236086228735969083725803783726835270544269111438958868687143351824775260462394240846)
    (ha : Cheap (fun x y z : E => if x+y=z then 1 else 0) j) :
    PowerCheap (fun (x y : Wrd G k × Wrd E k) (o : O) =>
      if P (fun i => ((x.1 i, (x.2 - y.2) i), y.1 i)) o then 1 else 0) r := by
  obtain ⟨d,hd,α,β,γ,h⟩ := word_add k ha
  have hj : 0 < j^k := by
    by_contra! hzero
    have : IsEmpty (Fin (j^k)) := ⟨fun e => (Nat.not_lt_of_ge hzero) (Nat.zero_le _ |>.trans_lt e.isLt)⟩
    have H := h 0 0 0
    simp at H
    omega
  have : Nonempty (Fin (j^k)) := ⟨⟨0,hj⟩⟩
  let F (x y : Wrd G k) (o : O) (t : Wrd E k) : ℤ :=
    if P (fun i => ((x i,t i),y i)) o then 1 else 0
  let key (x : Wrd G k) : Wrd A k := fun i => (split (x i)).1
  let rest (x : Wrd G k) : Wrd X k := fun i => (split (x i)).2
  let label (o : O) : Wrd A k := if h : ∃ u, P u o then
    key (fun i => (h.choose i).1.1) else Classical.arbitrary _
  have hlabel (u : Trip G E k) (o : O) (hu : P u o) :
      label o = key (fun i => (u i).1.1) := by
    have hp : ∃ v, P v o := ⟨u,hu⟩
    unfold label
    rw [dif_pos hp]
    exact funext (lock _ _ o hp.choose_spec hu)
  obtain ⟨code,tag,htag⟩ := pack_labels hq label
  let I := Fin (card O / q + card (Wrd A k))
  have : Nonempty I := ⟨(code (Classical.arbitrary O)).1⟩
  have : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  let join (i : I) (x : Wrd X k) : Wrd G k := fun t => split.symm (tag i t,x t)
  let D (x : Wrd X k) (y : Wrd G k) (z : Fin q) (e : Fin (j^k)) (_ : Unit) (i : I) :=
    ∑ t, F (join i x) y (Function.invFun code (i,z)) t * γ t e
  have raw := ribbon_rank placed (V := Unit) hN hr D (by simpa [Wrd] using hx)
    (by simpa [Wrd] using hy) (by simpa using ho) (by simpa using he)
    (by simp) (by simp) (by simpa [I,Wrd] using hi)
  let U := Wrd G k × Wrd E k
  have left := contract raw (fun x : U => rest x.1) (fun y : U => y.1)
    (fun x i => if tag i = key x.1 then 1 else 0) (fun e x => α e x.2) (fun e y => β e (-y.2))
  apply swapScale hd
  convert map_rank left id code id using 1
  funext x o y
  simp only [id_eq,D,Prod.mk.eta,Function.leftInverse_invFun code.injective o,
    interpolate (d := d) α β γ h]
  by_cases hk : tag (code o).1 = key x.1
  · have hjn : join (code o).1 (rest x.1) = x.1 := by
      funext t
      simp [join,hk,key,rest]
    simp only [hk, if_true, one_mul, hjn, F]
  · have hp : ¬ P (fun i => ((x.1 i,(x.2-y.2) i),y.1 i)) o :=
      fun hp => hk ((htag o).trans (hlabel _ o hp))
    simp only [hk,hp,if_false,mul_zero,zero_mul]

theorem gate_rank (placed : Aim) (P : Trip G E k → O → Prop)
    (split : G ≃ A × X)
    (lock : ∀ u v o, P u o → P v o → ∀ i, (split (u i).1.1).1 = (split (v i).1.1).1)
    {q : ℕ} (hq : 0 < q) (hN : 2 ≤ N) (hr : N^161406065776692199916864644611770471094663599439063095470356746461688400874059582971365152469 < r)
    (hx : card X ^ k ≤ N^22233327418603946891442730477740229491930849396293681724294744996403448047201406157479557243) (hy : card G ^ k ≤ N^63074310654690175627411814203544013218766119940562793163253613683546799871976666619873798088)
    (ho : q ≤ N^119841867663015052917606650032193869977095620775505915141136468556112761873238745682026221738) (he : j^k ≤ N^53358477992112415795824244586658227238416616164783606870278614703806896562487324091372727172) (hi : card O / q + card A ^ k ≤ N^40840983236086228735969083725803783726835270544269111438958868687143351824775260462394240846)
    (ha : Cheap (fun x y z : E => if x+y=z then 1 else 0) j)
    (hc : Cheap (fun x y z : C => if x+y=z then 1 else 0) m) :
    PowerCheap (gate (C := C) P) (r*m^k) := by
  let f (x : Wrd (Port G E C) k) :=
    (((fun i => (x i).1.1), (fun i => (x i).1.2)), (fun i => (x i).2))
  have raw := power_prod (uncolored_rank placed P split lock hq hN hr hx hy ho he hi ha) (word_add k hc)
  convert map_rank raw f f id using 1
  funext x y z
  simp only [gate,f,id_eq,Pi.sub_apply,ite_mul,one_mul,zero_mul,ite_and]
  rfl

end Boost.Shell
