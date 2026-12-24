/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Curve.Geometry

noncomputable section
open scoped Classical
namespace Boost.Curve.Plane
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

abbrev Pt := ℝ × ℝ

structure Chart (X : Type) [MetricSpace X] where
  f : Pt → X
  a : ℝ
  b : ℝ
  c : ℝ
  sq : ∀ p q : Pt, 0 ≤ p.2 → 0 ≤ q.2 → dist (f p) (f q) ^ 2 =
    (p.1-q.1)^2*a + (p.2-q.2)^2*b + 2*(p.1-q.1)*(p.2-q.2)*c

variable {X : Type} [MetricSpace X] (h : CATZero X) (T : ConeData X)
  {c d x : X} (ho : T.Opposite c d) (hx : T.Parallel c d x)

def lay (c d x : X) (p : Pt) :=
  if 0 ≤ p.1 then T.translate h c p.1 (T.scale p.2 x)
  else T.translate h d (-p.1) (T.scale p.2 x)

include ho hx in
private theorem lay_norm (p : Pt) (hp : 0 ≤ p.2) :
    T.normSq (lay h T c d x p) = p.1^2*T.normSq c + p.2^2*T.normSq x +
      2*p.1*p.2*T.pairing c x := by
  unfold lay
  split_ifs with he
  · rw [T.normSq_translate h _ _ he, T.normSq_scale hp, T.pairing_scale_right hp]
    ring
  · rw [T.normSq_translate h _ _ (neg_nonneg.mpr (le_of_not_ge he)), T.normSq_scale hp,
      T.pairing_scale_right hp, ← ho.1, show T.pairing d x = -T.pairing c x from by
        unfold ConeData.Parallel at hx; linarith]
    ring

include ho hx in
private theorem lay_pair (p q : Pt) (hp : 0 ≤ p.2) (hq : 0 ≤ q.2) :
    T.pairing (lay h T c d x p) (lay h T c d x q) =
      p.1*q.1*T.normSq c + p.2*q.2*T.normSq x + (p.1*q.2 + p.2*q.1)*T.pairing c x := by
  have P := T.parallel_scale hx hp
  have Q := T.parallel_scale hx hq
  have neg : T.pairing d x = -T.pairing c x := by unfold ConeData.Parallel at hx; linarith
  unfold lay
  split_ifs with a b b
  all_goals
    first
    | rw [T.pairing_translates_same h ho P Q a b]
    | rw [T.pairing_translates_opposite h ho P Q a (neg_nonneg.mpr (le_of_not_ge b))]
    | rw [T.pairing_comm, T.pairing_translates_opposite h ho Q P b
        (neg_nonneg.mpr (le_of_not_ge a))]
    | rw [T.pairing_translates_same h (ho.symm T) (P.symm T) (Q.symm T)
        (neg_nonneg.mpr (le_of_not_ge a)) (neg_nonneg.mpr (le_of_not_ge b))]
  all_goals simp only [T.pairing_scale hp hq, T.pairing_scale hq hp, T.pairing_scale_right hp,
    T.pairing_scale_right hq, T.pairing_self, neg, ← ho.1] <;> ring

def fromCone (ho : T.Opposite c d) (hx : T.Parallel c d x) : Chart X where
  f := lay h T c d x
  a := T.normSq c
  b := T.normSq x
  c := T.pairing c x
  sq p q hp hq := by
    rw [T.dist_sq, lay_norm h T ho hx p hp, lay_norm h T ho hx q hq, lay_pair h T ho hx p q hp hq]
    ring

variable (D : Chart X)

theorem same {p q r s : Pt} (hp : 0 ≤ p.2) (hq : 0 ≤ q.2) (hr : 0 ≤ r.2) (hs : 0 ≤ s.2)
    {t : ℝ} (ht : 0 ≤ t) (he : p - q = t • (r - s)) :
    dist (D.f p) (D.f q) = t * dist (D.f r) (D.f s) := by
  have h1 : p.1 - q.1 = t * (r.1 - s.1) := congrArg Prod.fst he
  have h2 : p.2 - q.2 = t * (r.2 - s.2) := congrArg Prod.snd he
  have e : dist (D.f p) (D.f q) ^ 2 = (t * dist (D.f r) (D.f s)) ^ 2 := by
    rw [D.sq p q hp hq, mul_pow, D.sq r s hr hs, h1, h2]
    ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg ht dist_nonneg)).mp e

end Boost.Curve.Plane
