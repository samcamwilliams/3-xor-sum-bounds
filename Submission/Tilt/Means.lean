/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Tilt.Site
import Submission.Tilt.Weight

noncomputable section
open scoped Classical
open Finset
open Fintype (card)
namespace Boost.Turn.Tilt

def term (b c : Fin 4) (u v : Frame) := (∑ h : Pos, (2:ℚ)^overlap b c u v h) / 7

def Diagonal := ∀ (b : Fin 4) (u : Frame), term b b u u = ![(8/7:ℚ),12/7,20/7,40/7] b
def Mixed := ∀ (b c : Fin 4) (u : Frame), (∑ v : Frame, term b c u v) /
  (card Frame : ℚ) = entry b c

theorem prod_mean {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (f : I → A → ℚ) :
    (∑ a : I → A, ∏ i, f i (a i)) / (card (I → A) : ℚ) =
      ∏ i, (∑ x, f i x) / (card A : ℚ) := by
  rw [prod_div_distrib, Fintype.prod_sum f, prod_const, card_univ,
    Fintype.card_fun, Nat.cast_pow]

variable {n : ℕ} (hc : Valid)

def factor (s t : Form n) := ∏ i, term (flag s.1 i) (flag t.1 i) (s.2 i) (t.2 i)

theorem mean_eq (s t : Form n) : (site hc n).mean s t = 2^(1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n) * factor s t := by
  change (∑ a : Shifts n, price s t a) / (card (Shifts n) : ℚ) = _
  simp only [price, ← mul_sum, mul_div_assoc]
  rw [prod_mean (fun i h => (2:ℚ)^size s t i h), show card Pos = 7 by decide,
    Nat.cast_ofNat]
  rfl

theorem diag_eq (hd : Diagonal) (n : ℕ) : (site hc n).diag = (2:ℚ)^(1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n) *
    ((8/7)^(21885978650801738288812829241120580574186442663003176897265665256699544844063221534914744309653012*n) * ((12/7)^(119653231986396559634095295536258855101751005953971268329004095645134279759931835512140587780331649*n) * ((20/7)^(64913683553058803636915969920144662990135399861793365917281859474556670337517517986013443054479009*n) * (40/7)^(43703482224401510809567177734742210887532645125461632071175632985082807429040830063032766896985816*n)))) := by
  have he (s : Form n) : factor s s =
      (8/7:ℚ)^(21885978650801738288812829241120580574186442663003176897265665256699544844063221534914744309653012*n) * ((12/7)^(119653231986396559634095295536258855101751005953971268329004095645134279759931835512140587780331649*n) * ((20/7)^(64913683553058803636915969920144662990135399861793365917281859474556670337517517986013443054479009*n) * (40/7)^(43703482224401510809567177734742210887532645125461632071175632985082807429040830063032766896985816*n))) := by
    unfold factor
    unfold Diagonal at hd
    simp_rw [hd]
    rw [split_prod s.1 ![(8/7:ℚ),12/7,20/7,40/7]]
    rfl
  change (∑ s : Form n, (site hc n).mean s s) / (card (Form n) : ℚ) = _
  simp_rw [mean_eq, he]
  rw [sum_const,card_univ,nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ (by positivity)]

theorem draw_sum (hm : Mixed) (s : Form n) (t : Counts n) :
    (∑ v : Draw n, factor s (t,v)) = mass s.1 t * (card (Draw n) : ℚ) := by
  apply (div_eq_iff (by positivity : (card (Draw n) : ℚ) ≠ 0)).mp
  change (∑ v : Draw n, ∏ i, term (flag s.1 i) (flag t i) (s.2 i) (v i)) / _ = _
  rw [prod_mean (fun i => term (flag s.1 i) (flag t i) (s.2 i))]
  exact prod_congr rfl fun i _ => hm _ _ _

theorem form_row (hm : Mixed) (s : Form n) : (∑ t, factor s t) ≤
    (card (Form n) : ℚ) * (overhead n * envelope n) := by
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp_rw [draw_sum hm, ← sum_mul]
  apply (mul_le_mul_of_nonneg_right (row_bound s.1) (Nat.cast_nonneg _)).trans_eq
  ac_rfl

theorem mix_le (hm : Mixed) (n : ℕ) : (site hc n).mix ≤
    (2:ℚ)^(1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n) * (overhead n * envelope n) := by
  change (∑ s : Form n, ∑ t : Form n, (site hc n).mean s t) / (card (Form n) : ℚ)^2 ≤ _
  rw [div_le_iff₀ (by positivity)]
  simp_rw [mean_eq, ← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun s _ => form_row hm s)) (by positivity))
  rw [sum_const,card_univ,nsmul_eq_mul,sq]
  exact le_of_eq (by ac_rfl)

end Boost.Turn.Tilt
