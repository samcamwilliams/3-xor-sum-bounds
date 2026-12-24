/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Scene
import Submission.Chord.Finish
import Submission.Chord.StrongPrice
import Submission.Chord.ScenicCenter

noncomputable section
open scoped Classical
namespace Boost.Chord
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

variable {X : Type} [MetricSpace X]

set_option maxHeartbeats 800000 in
private theorem segment_bound (T : ConeData X) (h : CATZero X) (A B C : X)
    {l m n p q t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (htot : l+m+n = 1)
    (hc : ∀ r, l*T.pairing r A + m*T.pairing r B + n*T.pairing r C ≤ 0)
    (heq : (1-t)*q^2+t*p^2 = t*(1-t)*dist A B^2 + dist (CATZero.segment h A B t) C^2) :
    (1-t)*T.normSq A+t*T.normSq B + (l*T.normSq A+m*T.normSq B+n*T.normSq C) ≤
      (l*t+m*(1-t))*dist A B^2 + n*((1-t)*q^2+t*p^2) := by
  have hs := hc (CATZero.segment h A B t)
  unfold ConeData.pairing at hs
  rw [T.normSq_segment h A B ht, dist_comm _ A, CATZero.segment_left h A B ht,
    CATZero.segment_right h A B ht] at hs
  linear_combination 2 * hs - ((1-t)*T.normSq A+t*T.normSq B) * htot - n * heq

set_option maxHeartbeats 800000 in
private theorem probe (P : SpectralPlacementPrices ℚ X) (h : CATZero X) (T : ConeData X)
    (A B C : X) {e Q : ℝ} {i j k : Leg} {a b c : Tip}
    (hp : P.diagonal {T.vertex,A,B,C} ≤ 1) (htot : i.m+j.m+k.m = 1)
    (hc : ∀ r, i.m*T.pairing r A + j.m*T.pairing r B + k.m*T.pairing r C ≤ 0)
    (ha : Res e Q i j k a b c) (hb : Res e Q j k i b c a)
    (hr : a.r = T.normSq A) (hs : b.r = T.normSq B) (hw : c.r = T.normSq C)
    (hx : a.d = dist B C) (hy : b.d = dist C A) (hz : c.d = dist A B)
    (hQ : Q = i.m*a.r+j.m*b.r+k.m*c.r) : Probe a b c k.m := by
  intro u v hu hv
  let t := v/(u+v)
  have hpos : 0 < u+v := by positivity
  have ht0 : 0 < t := div_pos hv hpos
  have ht1 : t < 1 := (div_lt_one hpos).mpr (by linarith)
  obtain ⟨p,q,hp0,hpx,hq0,hqy,hsum,heq,htest⟩ := all_chord P h T A B C t ht0 ht1 hp
  rw [← hx] at hpx
  rw [← hy] at hqy
  rw [← hz] at hsum
  rw [← hr, ← hs, ← hw, ← hz] at htest
  refine ⟨p,q,hp0,hpx,hq0,hqy,hsum,?_,htest⟩
  have hseg := segment_bound T h A B C ⟨ht0.le,ht1.le⟩ htot hc heq
  rw [← hr, ← hs, ← hw, ← hQ, ← hz] at hseg
  have hmul : (u+v)*t = v := mul_div_cancel₀ _ hpos.ne'
  linear_combination mul_le_mul_of_nonneg_left hseg hpos.le +
    (a.r - b.r + (i.m-j.m)*c.d^2 + k.m*(p^2-q^2)) * hmul - u * ha.dd - v * hb.dd

private def deficit (Q : ℝ) (j k : Leg) (r y z : ℝ) :=
  (j.m*z^2+k.m*y^2-Q-r)/2

private def tip (e Q : ℝ) (i j k : Leg) (r s w x y z : ℝ) : Tip :=
  let E := i.s^2-x^2
  let U := j.t * deficit Q k i s z x + k.t * deficit Q i j w x y -
    i.m*j.t*k.t*(e-E/i.t-(j.s^2-y^2)/j.t-(k.s^2-z^2)/k.t)/2
  ⟨r,x,deficit Q j k r y z,E,U,i.f*U+j.t*k.t*i.f^2*E⟩

private theorem tip_res (e Q : ℝ) (i j k : Leg) (r s w x y z : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ i.s) :
    Res e Q i j k (tip e Q i j k r s w x y z) (tip e Q j k i s w r y z x)
      (tip e Q k i j w r s z x y) := by
  refine ⟨hx,hx',?_,rfl,rfl,rfl⟩
  change 2*((j.m*z^2+k.m*y^2-Q-r)/2) = j.m*z^2+k.m*y^2-Q-r
  ring

private theorem rotate (P : SpectralPlacementPrices ℚ X) {o A B C : X}
    (hp : P.diagonal {o,A,B,C} ≤ 1) : P.diagonal {o,B,C,A} ≤ 1 := by
  have he : ({o,B,C,A} : Finset X) = {o,A,B,C} := by
    ext r
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rwa [he]

set_option maxHeartbeats 800000 in
private theorem realize (P : SpectralPlacementPrices ℚ X) (h : CATZero X) (T : ConeData X)
    (A B C : X) {e : ℝ} {i j k : Leg} (rule : Rule e i j k)
    (hp : P.diagonal {T.vertex,A,B,C} ≤ 1)
    (hc : ∀ r, i.m*T.pairing r A + j.m*T.pairing r B + k.m*T.pairing r C ≤ 0)
    (hx : dist B C ≤ i.s) (hy : dist C A ≤ j.s) (hz : dist A B ≤ k.s) :
    ∃ (Q : ℝ) (a b c : Tip), a.r = T.normSq A ∧ b.r = T.normSq B ∧ c.r = T.normSq C ∧
      Scene e Q i j k a b c := by
  let Q := i.m*T.normSq A+j.m*T.normSq B+k.m*T.normSq C
  have ha := tip_res e Q i j k (T.normSq A) (T.normSq B) (T.normSq C)
    (dist B C) (dist C A) (dist A B) dist_nonneg hx
  have hb := tip_res e Q j k i (T.normSq B) (T.normSq C) (T.normSq A)
    (dist C A) (dist A B) (dist B C) dist_nonneg hy
  have hd := tip_res e Q k i j (T.normSq C) (T.normSq A) (T.normSq B)
    (dist A B) (dist B C) (dist C A) dist_nonneg hz
  have hp' := rotate P hp
  have hp'' := rotate P hp'
  have hab := probe P h T A B C hp rule.cap hc ha hb rfl rfl rfl rfl rfl rfl rfl
  have hbc := probe P h T B C A hp' (by linarith only [rule.cap])
    (fun r => by rw [add_comm _ (i.m * _), ← add_assoc]; exact hc r)
    hb hd rfl rfl rfl rfl rfl rfl (by rw [add_comm _ (i.m * _), ← add_assoc]; rfl)
  have hca := probe P h T C A B hp'' (by linarith only [rule.cap])
    (fun r => by rw [add_assoc, add_comm (k.m * _) _]; exact hc r)
    hd ha rfl rfl rfl rfl rfl rfl (by rw [add_assoc, add_comm (k.m * _) _]; rfl)
  exact ⟨Q,_,_,_,rfl,rfl,rfl,rfl,ha,hb,hd,hbc,hca,hab⟩

theorem scenic : Scenic := by
  intro X _ _ P h A B C e i j k rule hp hx hy hz
  have hi : 0 < i.m := rule.mi.symm ▸ mul_pos rule.ui (add_pos rule.fj rule.fk)
  have hj : 0 < j.m := rule.mj.symm ▸ mul_pos rule.uj (add_pos rule.fi rule.fk)
  have hk : 0 < k.m := rule.mk'.symm ▸ mul_pos rule.uk (add_pos rule.fi rule.fj)
  obtain ⟨o,hpo,hc⟩ := scenic_center P h A B C hi hj hk rule.cap hp
  obtain ⟨R,hR⟩ := cone_price4 P h o
  have hv : TangentCone.log h o o = (TangentCone.coneData h o).vertex := by
    symm
    exact dist_eq_zero.mp ((TangentCone.dist_vertex_log h o o).trans (dist_self o))
  have hr := (hR o A B C).trans hpo
  rw [hv] at hr
  obtain ⟨Q,a,b,c,ha,hb,hd,scene⟩ := realize R (TangentCone.catZero h o)
    (TangentCone.coneData h o) (TangentCone.log h o A) (TangentCone.log h o B)
    (TangentCone.log h o C) rule hr hc ((TangentCone.dist_log_le h o B C).trans hx)
    ((TangentCone.dist_log_le h o C A).trans hy) ((TangentCone.dist_log_le h o A B).trans hz)
  exact ⟨o,Q,a,b,c,ha.trans (TangentCone.normSq_log h o A),hb.trans (TangentCone.normSq_log h o B),
    hd.trans (TangentCone.normSq_log h o C),scene⟩

end Boost.Chord
