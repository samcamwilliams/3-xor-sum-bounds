/- Revised for the localized price bound. See BREAK.md. -/
/- Modified 2026-12-20 by Jerry Jiaheng Chen (@CubeJerry) with Google Antigravity
   for a 248 ppm row bias and tangent-ray repricing. See PROOF.md. -/
/- Modified for the two-sided tilt and the 1.818989614 bound. See PROOF.md. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Paint.Seven
import Submission.Paint.Oracle
import Submission.Shell.Oracle
import Submission.Shell.Many
import Submission.Shell.Single
import Submission.Shell.Gate
import Submission.Shell.Panel
import Submission.Shell.Compress
import Submission.Offset.AddRank

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Paint
open Joint Offset Tensor Shell Turn
open Mid (Bits)
open Mid.FrameBuild (bits_card)

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

private theorem plus {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {i j : ℕ}
    (hx : addition X i) (hy : addition Y j) : addition (X × Y) (i*j) := by
  unfold addition at *
  convert Cheap.prod hx hy using 1
  funext x y z
  by_cases he : x.1+y.1=z.1 <;> simp [Prod.ext_iff,he]

private theorem vecRank (p i : ℕ) [Fact p.Prime] : addition (Vec p i) ((2*p)^i) := by
  unfold addition
  convert addRank p i using 1; funext x y z; congr 1

private theorem refinePanel {G E A X O : Type} [AddCommGroup G] [AddCommGroup E]
    {f d h t o J b k : ℕ} {B : Board G E f d h t o} {L : Flag h J}
    (split : G ≃ A × X) (hl : ∀ u v, (B.loc u).1 = (B.loc v).1 → (split u.1.1).1 = (split v.1.1).1)
    (P : Panel B L b k O) : ∃ Q : Panel B L b k O,
      ∀ u v o, Q.accept u o → Q.accept v o → ∀ i, (split (u i).1.1).1 = (split (v i).1.1).1 := by
  let Q : Panel B L b k O := {
    key := P.key
    accept := fun u o => P.accept u o ∧ ∃ a w, degree a ≤ (b+1)*k + J ∧ P.key a w = o
    spec := by
      intro a ha u v
      rw [P.spec a ha u v]
      exact and_iff_left ⟨a,u,ha,rfl⟩ }
  refine ⟨Q,?_⟩
  rintro u v o ⟨hu,a,w,ha,rfl⟩ hv i
  have h₁ := (P.spec a ha w u).mp hu i
  have h₂ := (P.spec a ha w v).mp hv.1 i
  have h := congrArg Prod.fst (h₁.trans h₂.symm)
  exact hl _ _ h

theorem priced (placed : Curve.Aim) {bodyBits labelBits free drop : ℕ} {p g a x e l c f d h t o o' k T J b v N r W Ω : ℕ} [Fact p.Prime]
    (B : Board (Vec p g) (Vec p e × Vec p l) f d h t (2^o)) [roster : Roster B]
    (K : Vec p g × Vec p e × Vec p l → RBits f d) (hc : Canonical B K) (rep : B.rotor.reps (2^o'))
    {vv lower : ℕ} (thin : Thins B drop) (hdro : drop ≤ bodyBits-lower*b) (_hfree : free ≤ f)
    (parts : Vec p g ≃+ Vec p a × Vec p x)
    (fixed : ∀ u v, (B.loc u).1 = (B.loc v).1 → (parts u.1.1).1 = (parts v.1.1).1)
    (ha : (∑ a, B.rotor.area a) ≤ 2^(bodyBits+5))
    (hd : (∑ a, (B.dual a).card) ≤ 2^(free+labelBits+5)) (hz : (B.dual 0).card ≤ 2^f)
    (hlabel : 7^h ≤ 2^labelBits) (low : 2^lower ≤ 7^v) (upper : 7^v ≤ 2^vv)
    (hsize : h = J*v) (hJ : 0 < J) (hb : b ≤ J) (hk : 0 < k)
    (hN : 2 ≤ N) (hr : N^161406059453269661690700543565109474663840597161503365845506897769466423945053339472548523286 < r) (hx : (p^g)^k ≤ N^63074302979016844418890447993180755928210273749988758291050580188138778056149596446493622068)
    (hsub : (p^x)^k ≤ N^22232683992684635319042808774818534461381246710966042437728171004734112916016874191154544335) (hwire : 2*(p^a)^k ≤ N^40841618986332209099847639218362221466829027039022715853322409183404665140132722255339077734)
    (ho : 2*((J+1)^k*((2^o)^k*2^(vv*((b+1)*k+J)))) ≤ N^160682848201384938779755686434612580244107962749088444912037479443707881700654815565131578458)
    (he : ((2*p)^(e+l))^k ≤ N^53358485505192098786417009813834056503841645492806343326829127942495329586846657571336864582)
    (hpt : (p^g*(p^e*p^l)*p^g)^k ≤ r*((2*p)^c)^k)
    (hT : 0 < T) (hw : 7^h*(J+1)^2 ≤ T) (hm : (J+1)^k*(r*((2*p)^c)^k) ≤ T^k)
    (hl : R J * 2^(free+labelBits-lower*b)*(p^g*p^e) ≤ T)
    (hy : R J * 2^(bodyBits-lower*b) ≤ T)
    (tar : Tariff p l c (R J * 2^(bodyBits-lower*b)) (R J * 2^(bodyBits-lower*b-drop))
      (R J * 2^(labelBits-lower*b)*(card (Body f d) / 2^drop * p^e)) (p^e) T W Ω)
    (hwpos : 0 < W) (tc : (2*p)^(g+(g+(e+l))) ≤ T) (tp : 2^o'*(7^h*128) ≤ T) (tb : card (Body f d) ≤ T) :
    LargeOracle (Vec p g) (Vec p e) (Vec p l × Vec p c) k (T^k) := by
  obtain ⟨L,slots,sizes⟩ := support_counts B hlabel low upper hsize hJ hb ha hd hz
  obtain ⟨O,inst,ne,⟨P₀⟩,bound₀⟩ := panel B L b k vv slots
  obtain ⟨P,locking⟩ := refinePanel parts.toEquiv fixed P₀
  have vec (i : ℕ) : card (Vec p i) = p^i := by simp [Vec,ZMod.card]
  have hn : 0 < N := by omega
  have total := (Nat.mul_le_mul_left 2 bound₀).trans ho
  have bound : card O ≤ N^160682848201384938779755686434612580244107962749088444912037479443707881700654815565131578458 := by omega
  have grouped : card O / N^119841229215052729679908047216250358777278935710065729058715070260303216560522093309792500724 + (p^a)^k ≤ N^40841618986332209099847639218362221466829027039022715853322409183404665140132722255339077734 := by
    have he : N^160682848201384938779755686434612580244107962749088444912037479443707881700654815565131578458 = N^40841618986332209099847639218362221466829027039022715853322409183404665140132722255339077734 * N^119841229215052729679908047216250358777278935710065729058715070260303216560522093309792500724 := by rw [← pow_add]
    rw [he] at total
    have H := Nat.le_of_mul_le_mul_right (show 2*(card O / N^119841229215052729679908047216250358777278935710065729058715070260303216560522093309792500724) * N^119841229215052729679908047216250358777278935710065729058715070260303216560522093309792500724 ≤ N^40841618986332209099847639218362221466829027039022715853322409183404665140132722255339077734 * N^119841229215052729679908047216250358777278935710065729058715070260303216560522093309792500724 by
      rw [mul_assoc]; exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans total) (pow_pos hn _)
    omega
  have rank := gate_rank placed (C := Vec p c) (m := (2*p)^c) P.accept parts.toEquiv locking
    (pow_pos hn 119841229215052729679908047216250358777278935710065729058715070260303216560522093309792500724) hN hr (by rw [vec]; exact hsub) (by rw [vec]; exact hx) le_rfl he
    (by rw [vec]; exact grouped)
    (by rw [pow_add]; exact plus (vecRank p e) (vecRank p l))
    (by convert addRank p c using 1; funext x y z; congr 1)
  have hr' : 0 < r := lt_trans (pow_pos hn _) hr
  have hp := (Fact.out (p := p.Prime)).pos
  have big : 0 < r*((2*p)^c)^k := by positivity
  have lower : N^160682848201384938779755686434612580244107962749088444912037479443707881700654815565131578458 ≤ r := (Nat.pow_le_pow_right hn (by decide : 160682848201384938779755686434612580244107962749088444912037479443707881700654815565131578458 ≤ 161406059453269661690700543565109474663840597161503365845506897769466423945053339472548523286)).trans hr.le
  have col := Nat.pow_le_pow_left (Nat.pow_le_pow_left (show p ≤ 2*p by omega) c) k
  have one : Single B L b k (r*((2*p)^c)^k) (Vec p c) := single P hk big (by
    simp only [Port,Wrd,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,vec]
    rw [mul_pow,mul_pow]
    refine Nat.mul_le_mul ?_ col
    have le := Nat.mul_le_mul hx ((Nat.pow_le_pow_left (Nat.pow_le_pow_left (show p ≤ 2*p by omega) (e+l)) k).trans he)
    rw [← pow_add] at le
    rw [← pow_add p e l]
    exact le.trans ((Nat.pow_le_pow_right hn (by decide : 63074302979016844418890447993180755928210273749988758291050580188138778056149596446493622068+53358485505192098786417009813834056503841645492806343326829127942495329586846657571336864582 ≤ 160682848201384938779755686434612580244107962749088444912037479443707881700654815565131578458)).trans lower))
    (by
      simp only [Wrd,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,vec]
      exact Nat.mul_le_mul (bound.trans lower) col) rank
  have dense : Many B L b k (r*((2*p)^c)^k) (Vec p c) := many hb
    (by simp only [Point,Fintype.card_prod,vec]; exact hpt) one
  let split (i j : ℕ) : Vec p (i+j) ≃+ Vec p i × Vec p j :=
    { toEquiv := (Fin.appendEquiv i j).symm, map_add' := by intros; rfl }
  let A := (split g e).symm
  let join := ((AddEquiv.refl (Vec p g)).prodCongr (split e l).symm).trans (split g (e+l)).symm
  let Q := (join.prodCongr (AddEquiv.refl (Vec p g))).trans (split (g+(e+l)) g).symm
  obtain ⟨z,act⟩ := rep
  choose a d' ha using act
  let φ : Fin (2^o') ≃ Bits o' := Fintype.equivOfCardEq (by rw [Fintype.card_fin,bits_card])
  let F : Album (Bits o') B.rotor := ⟨z ∘ φ.symm,fun w => (φ (a w),d' w),fun w => by
    simp only [Function.comp_apply,Equiv.symm_apply_apply,ha]⟩
  have group := plus (vecRank p g) (plus (vecRank p g) (plus (vecRank p e) (vecRank p l)))
  have seven : addition (Septs h) (7^h * 128) := by
    unfold addition; convert sevenRank h using 1; funext x y z; congr 1
  have bits := plus (binaryRank o') seven
  intro I scale length env D
  refine solve B K hc thin hdro F L A Q hT hw hm (by rw [vec,vec]; exact hl) hy (by rw [vec]; exact tar)
    hwpos group ?_ bits ?_ ?_ ?_ ?_ sizes dense D
  · simp only [Fintype.card_prod,vec,← pow_add]; exact Nat.pow_le_pow_left (by omega) _
  · rw [Fintype.card_prod,bits_card,septs_card]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by decide))
  · simpa only [← pow_add] using tc
  · simpa only [← pow_add] using tp
  · exact tb

end Boost.Paint
