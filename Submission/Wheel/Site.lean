/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Wheel.Defs

noncomputable section
open scoped Classical
open Fintype (card)
open Finset
namespace Boost.Wheel.Sites

structure Site where
  Z : Type
  Y : Type
  F : Type
  H : Type
  [fz : Fintype Z]
  [fy : Fintype Y]
  [ff : Fintype F]
  [nf : Nonempty F]
  [fh : Fintype H]
  [gh : AddCommGroup H]
  seven : ∀ h : H, (7 : ℕ) • h = 0
  act : F → F → H → Z × Y → Z × Y
  comp : ∀ i j k a b w, act i k (a+b) w = act j k a (act i j b w)
  zero : ∀ i w, act i i 0 w = w
  cost : F → F → H → ℚ
  bound : ∀ i j h, ∃ s : Finset (Z × Y), (s.card : ℚ) ≤ cost i j h ∧
    ∀ w, (w.1, (act i j h w).2) ∈ s

attribute [instance] Site.fz Site.fy Site.ff Site.nf Site.fh Site.gh

namespace Site
variable (S T : Site)

def mean (i j : S.F) := (∑ h, S.cost i j h) / (card S.H : ℚ)
def diag := (∑ i, S.mean i i) / (card S.F : ℚ)
def mix := (∑ i, ∑ j, S.mean i j) / (card S.F : ℚ)^2

theorem cost_nn (i j : S.F) (h : S.H) : 0 ≤ S.cost i j h := by
  obtain ⟨s, hs, _⟩ := S.bound i j h
  exact (Nat.cast_nonneg _).trans hs

theorem mean_nn (i j : S.F) : 0 ≤ S.mean i j := by
  exact div_nonneg (sum_nonneg fun h _ => S.cost_nn i j h) (Nat.cast_nonneg _)

theorem mix_nn : 0 ≤ S.mix := by
  exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => S.mean_nn i j) (sq_nonneg _)

def pair : Site where
  Z := S.Z × T.Z
  Y := S.Y × T.Y
  F := S.F × T.F
  H := S.H × T.H
  seven h := Prod.ext (S.seven h.1) (T.seven h.2)
  act i j h w :=
    let u := S.act i.1 j.1 h.1 (w.1.1, w.2.1)
    let v := T.act i.2 j.2 h.2 (w.1.2, w.2.2)
    ((u.1,v.1), (u.2,v.2))
  comp i j k a b w := by
    simp only [Prod.fst_add, Prod.snd_add, S.comp i.1 j.1 k.1, T.comp i.2 j.2 k.2]
  zero i w := by simp [S.zero,T.zero]
  cost i j h := S.cost i.1 j.1 h.1 * T.cost i.2 j.2 h.2
  bound i j h := by
    obtain ⟨s, hs, us⟩ := S.bound i.1 j.1 h.1
    obtain ⟨t, ht, ut⟩ := T.bound i.2 j.2 h.2
    refine ⟨(s ×ˢ t).image (fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2))), ?_, ?_⟩
    · apply (Nat.cast_le.mpr card_image_le).trans
      rw [card_product, Nat.cast_mul]
      exact mul_le_mul hs ht (Nat.cast_nonneg _) (S.cost_nn _ _ _)
    · intro w
      exact mem_image.mpr ⟨((w.1.1,(S.act i.1 j.1 h.1 (w.1.1,w.2.1)).2),
        (w.1.2,(T.act i.2 j.2 h.2 (w.1.2,w.2.2)).2)),
        mem_product.mpr ⟨us (w.1.1,w.2.1), ut (w.1.2,w.2.2)⟩, rfl⟩

theorem sep {A B : Type} [Fintype A] [Fintype B] (f : A → ℚ) (g : B → ℚ) :
    (∑ x : A × B, f x.1 * g x.2) = (∑ i, f i) * (∑ j, g j) := by
  rw [Fintype.sum_prod_type, sum_mul_sum]

theorem pair_mean (i j : S.F × T.F) :
    (S.pair T).mean i j = S.mean i.1 j.1 * T.mean i.2 j.2 := by
  unfold mean
  change (∑ x : S.H × T.H, S.cost i.1 j.1 x.1 * T.cost i.2 j.2 x.2) / (card (S.H × T.H) : ℚ) = _
  rw [sep, Fintype.card_prod, Nat.cast_mul, div_mul_div_comm]

theorem pair_diag : (S.pair T).diag = S.diag * T.diag := by
  unfold diag
  change (∑ i : S.F × T.F, (S.pair T).mean i i) / (card (S.F × T.F) : ℚ) = _
  simp_rw [pair_mean]
  rw [sep (fun i => S.mean i i) (fun i => T.mean i i), Fintype.card_prod, Nat.cast_mul,
    div_mul_div_comm]

theorem pair_mix : (S.pair T).mix = S.mix * T.mix := by
  unfold mix
  change (∑ i : S.F × T.F, ∑ j : S.F × T.F, (S.pair T).mean i j) / (card (S.F × T.F) : ℚ)^2 = _
  simp_rw [pair_mean, sep (S.mean _) (T.mean _)]
  rw [sep (fun i => ∑ j, S.mean i j) (fun i => ∑ j, T.mean i j), Fintype.card_prod,
    Nat.cast_mul, mul_pow, div_mul_div_comm]

theorem repeat_exists (n : ℕ) (hn : 0 < n) : ∃ U : Site,
    card U.Z = card S.Z ^ n ∧ card U.Y = card S.Y ^ n ∧
    U.diag = S.diag ^ n ∧ U.mix = S.mix ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n = 0
    · subst n; exact ⟨S, by simp⟩
    obtain ⟨U, hz, hy, hd, hm⟩ := ih (by omega)
    refine ⟨U.pair S, ?_, ?_, ?_, ?_⟩
    · change card (U.Z × S.Z) = _
      rw [Fintype.card_prod, hz, pow_succ]
    · change card (U.Y × S.Y) = _
      rw [Fintype.card_prod, hy, pow_succ]
    · rw [pair_diag, hd, pow_succ]
    · rw [pair_mix, hm, pow_succ]

end Site
end Boost.Wheel.Sites
