/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.Auction
import Submission.Joint.Graph

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Joint
open Offset

def bitD (L : ℕ) := L * 3720899393859999999999998745 / 12729798787719999999999997494
def bitR (L : ℕ) := L * 3720899393859999999999998745 / 12729798787719999999999997494

structure Dimensions (p r c d u l : ℕ) [Fact p.Prime] (K H : Type)
    [Fintype K] [Fintype H] [AddCommGroup K] [AddCommGroup H] (L : ℕ) : Prop where
  packing : ∃ g, Nonempty (((K × H) × Vec p r) ≃+ Vec p g) ∧ GraphSize p g c d l
  fillD : p^u * 2^(bitD L) ≤ 2^(active L)
  fillR : p^u * 2^(bitR L) ≤ 2^(L - active L)
  left : 2^(bitD L) * p^r ≤ p^(leftN*l)
  right : card K * 2^(bitR L) * p^r ≤ p^(rightN*l)
  queries : p^u * card (K × H) * p^r ≤ capT p baseK l
  proj : d ≤ c

structure Pricing (p r c d u l : ℕ) [Fact p.Prime] (K H : Type)
    [Fintype K] [Fintype H] [AddCommGroup K] [AddCommGroup H] (L cap B M T : ℕ) : Prop
    extends Dimensions p r c d u l K H L where
  high : L ≤ 200 * cap
  typical : 2^(L*2639500000000000000000000000/12729798787719999999999997494+200) * (M^2 * B * (card K * p^r))^200 ≤ T^200 * p^u
  rare : M^2 * B * heavyTime p l ≤ T * p^r * 2^(bitD L + bitR L)
  outputs : ∃ v : ℕ, 2^(L*2639500000000000000000000000/12729798787719999999999997494+200) * (p^u)^199 ≤ (p^v)^200 ∧
    M^2 * B * card K * p^v * p^r * p^(c-d+bill*l) ≤ T * p^c

def PanelGoal : Prop := ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime] {K H : Type}
    [Fintype K] [Fintype H] [AddCommGroup K] [AddCommGroup H]
    {L cap B M T q v R r c d u l : ℕ} (w : Fin L → K × H),
    JetRates K H (Vec p r) (Vec p c) L cap B M T q v R → Pricing p r c d u l K H L cap B M T →
    Panel w (Vec p r) (Vec p c) cap B M T

end Boost.Joint
