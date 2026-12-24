/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.IsolateSplit

noncomputable section
open scoped Classical
open Finset
namespace Boost.Offset.Isolation

variable {n d p k g : ℕ} (T : Trial n d)

def restrict (A B C : Finset (Fin n)) : Trial n d := { T with Ls := A, Rs := B, Us := C }

theorem restrict_regular (hr : Regular T p g) {A B C : Finset (Fin n)}
    (ha : A ⊆ T.Ls) (hb : B ⊆ T.Rs) (hc : C ⊆ T.Us) : Regular (restrict T A B C) p g := by
  obtain ⟨⟨hl,hr⟩,⟨i,j,li,rj⟩,hm,hs,hu,fl,fr,fu⟩ := hr
  exact ⟨⟨fun a h => hl a (ha h),fun b h => hr b (hb h)⟩,
    ⟨i,j,fun a h => li a (ha h),fun b h => rj b (hb h)⟩,
    fun a h b k a' h' b' k' => hm a (ha h) b (hb k) a' (ha h') b' (hb k'),
    fun a h b k c m => hs a (ha h) b (hb k) c (hc m),fun c h => hu c (hc h),
    fun a h a' h' => fl a (ha h) a' (ha h'),fun b h b' h' => fr b (hb h) b' (hb h'),
    fun c h c' h' => fu c (hc h) c' (hc h')⟩

theorem yes_mono {A B C : Finset (Fin n)} (ha : A ⊆ T.Ls) (hb : B ⊆ T.Rs) (hc : C ⊆ T.Us) :
    (restrict T A B C).yes → T.yes := by
  rintro ⟨a,h,b,k,c,m,he⟩
  exact ⟨a,ha h,b,hb k,c,hc m,he⟩

def volume := T.Ls.card * T.Rs.card * T.Us.card

theorem volume_le : volume T ≤ n^3 := by
  have h (S : Finset (Fin n)) : S.card ≤ n := by simpa using card_le_univ S
  rw [show n^3 = n*n*n by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul (h _) (h _)) (h _)

theorem volume_pos (h : T.yes) : 0 < volume T := by
  obtain ⟨a,ha,b,hb,c,hc,_⟩ := h
  exact Nat.mul_pos (Nat.mul_pos (card_pos.mpr ⟨a,ha⟩) (card_pos.mpr ⟨b,hb⟩)) (card_pos.mpr ⟨c,hc⟩)

variable [NeZero p] (G : Rows p k d)

def core : Trial n d := restrict T (mainSet G T.Ls T.L) (mainSet G T.Rs T.R) (mainSet G T.Us T.U)
def left : Trial n d := restrict T (removed G T.Ls T.L) T.Rs T.Us
def right : Trial n d := restrict T T.Ls (removed G T.Rs T.R) T.Us
def target : Trial n d := restrict T T.Ls T.Rs (removed G T.Us T.U)

theorem unique_core : Unique (core T G) G := ⟨main_inj ..,main_inj ..,main_inj ..⟩

theorem regular_core (h : Regular T p g) : Regular (core T G) p g :=
  restrict_regular T h (main_sub ..) (main_sub ..) (main_sub ..)

omit [NeZero p] in
theorem regular_left (h : Regular T p g) : Regular (left T G) p g :=
  restrict_regular T h (Prune.removed_sub ..) (Subset.refl _) (Subset.refl _)

omit [NeZero p] in
theorem regular_right (h : Regular T p g) : Regular (right T G) p g :=
  restrict_regular T h (Subset.refl _) (Prune.removed_sub ..) (Subset.refl _)

omit [NeZero p] in
theorem regular_target (h : Regular T p g) : Regular (target T G) p g :=
  restrict_regular T h (Subset.refl _) (Subset.refl _) (Prune.removed_sub ..)

theorem cover (h : Regular T p g) :
    T.yes ↔ (core T G).yes ∨ (left T G).yes ∨ (right T G).yes ∨ (target T G).yes := by
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,he⟩
    by_cases hl : a ∈ removed G T.Ls T.L
    · exact .inr (.inl ⟨a,hl,b,hb,c,hc,he⟩)
    by_cases hr : b ∈ removed G T.Rs T.R
    · exact .inr (.inr (.inl ⟨a,ha,b,hr,c,hc,he⟩))
    by_cases hu : c ∈ removed G T.Us T.U
    · exact .inr (.inr (.inr ⟨a,ha,b,hb,c,hu,he⟩))
    obtain ⟨fl,fr,fu⟩ := h.2.2.2.2.2
    obtain ⟨a',ha',ea⟩ := representative G T.Ls T.L T.l fl a ha hl
    obtain ⟨b',hb',eb⟩ := representative G T.Rs T.R T.r fr b hb hr
    obtain ⟨c',hc',ec⟩ := representative G T.Us T.U T.u fu c hc hu
    rw [ea,eb,ec] at he
    exact .inl ⟨a',ha',b',hb',c',hc',he⟩
  · rintro (hm|hl|hr|hu)
    · exact yes_mono T (main_sub ..) (main_sub ..) (main_sub ..) hm
    · exact yes_mono T (Prune.removed_sub ..) (Subset.refl _) (Subset.refl _) hl
    · exact yes_mono T (Subset.refl _) (Prune.removed_sub ..) (Subset.refl _) hr
    · exact yes_mono T (Subset.refl _) (Subset.refl _) (Prune.removed_sub ..) hu

omit [NeZero p] in
theorem next_volume {b r : ℕ} (h : volume T < b^(r+1))
    (hs : (clashes G T.Ls T.L).card * b ≤ T.Ls.card ∧
      (clashes G T.Rs T.R).card * b ≤ T.Rs.card ∧ (clashes G T.Us T.U).card * b ≤ T.Us.card) :
    volume (left T G) < b^r ∧ volume (right T G) < b^r ∧ volume (target T G) < b^r := by
  have side (S : Finset (Fin n)) (V : Fin n → Fin d → ℤ)
      (hs : (clashes G S V).card * b ≤ S.card) : (removed G S V).card * b ≤ S.card :=
    (Nat.mul_le_mul_right _ card_image_le).trans hs
  have cut (Q : Trial n d) (hq : volume Q * b ≤ volume T) : volume Q < b^r := by
    rw [pow_succ] at h
    exact Nat.lt_of_mul_lt_mul_right (hq.trans_lt h)
  refine ⟨cut _ ?_,cut _ ?_,cut _ ?_⟩
  · change (removed G T.Ls T.L).card * T.Rs.card * T.Us.card * b ≤ _
    rw [mul_right_comm _ T.Us.card, mul_right_comm _ T.Rs.card]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (side _ _ hs.1))
  · change T.Ls.card * (removed G T.Rs T.R).card * T.Us.card * b ≤ _
    rw [mul_right_comm _ T.Us.card, mul_assoc T.Ls.card]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (side _ _ hs.2.1))
  · change T.Ls.card * T.Rs.card * (removed G T.Us T.U).card * b ≤ _
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (side _ _ hs.2.2)

end Boost.Offset.Isolation
