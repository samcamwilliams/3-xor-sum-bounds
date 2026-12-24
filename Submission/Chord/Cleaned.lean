/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Measure
import Submission.Chord.PrecisePi

noncomputable section
namespace Boost.Chord

private theorem eval_turn (ref la eta tk P v E b : ℝ) (u : Triple) :
    (trend ref la eta tk u).eval (P-v) E b = ref + u.dot (turn la eta tk P v E b) := by
  dsimp only [trend, Trend.eval, Triple.dot, turn]
  ring

private theorem det_gap (r a : Triple) (g : ℝ) :
    det3 r.x r.y r.z (a.x-g) a.y a.z + g*(2*(cofOff r a).x+r.x*g) = discr r a := by
  dsimp only [discr, det3, cofOff, Triple.sub, Triple.cross, Triple.hadamard]
  ring

private theorem baseD_eq (nominal : Nominal) {e : ℝ} {i j k : Leg} (hr : Rule e i j k)
    (P : ℝ) :
    let r := groundR e i j k
    let a := groundA e P i j k r
    baseD e P i j k r a = discr r a := by
  intro r a
  let g := (i.s-e-P/2)*P
  have hx : a.x-g = (r.y+r.z-(i.s-e)^2)/2 := by
    dsimp only [a, groundA, g]
    ring
  have hd : det3 r.x r.y r.z (a.x-g) a.y a.z = vol e i j k := by
    rw [hx]
    exact (nominal hr).2
  rw [baseD, ← hd]
  exact det_gap r a g

private def off (r : Triple) (p q d : ℝ) : Triple :=
  ⟨(r.y+r.z-p)/2, (r.z+r.x-q)/2, (r.x+r.y-d)/2⟩

private theorem off_eq (e P v E b : ℝ) (i j k : Leg) (r y : Triple) :
    off (r.add y) ((i.s-e-(v-E/k.t-b))^2) ((j.s-b)^2) (k.s^2-E) =
      ((groundA e P i j k r).add y.nbr.half).add
        (turn (lam i.s e P v E k.t b) (j.s-b/2) k.t P v E b) := by
  dsimp only [off, Triple.add, Triple.nbr, Triple.half, groundA, turn, lam]
  congr 1 <;> ring

private theorem cofDot_eq (r a h : Triple) :
    cofDot r a (lights h) (sparks h) = dual3 r.x r.y r.z a.x a.y a.z h.x h.y h.z := by
  dsimp only [cofDot, cofDiag, cofOff, Triple.dot, Triple.cross, Triple.sub,
    Triple.hadamard, lights, sparks, Triple.sum, dual3, dot3]
  ring

private theorem price_bound (scalar : Scalar) {r h : Triple} {p q d z : ℝ}
    (hx : 0 < h.x) (hy : 0 < h.y) (hz : 0 < h.z)
    (ht : test (lengths r.x r.y r.z p q d) z) :
    (discr r (off r p q d))^3 ≤
      (3*Real.pi*(h.sum*bulb h)*z*(cofDot r (off r p q d) (lights h) (sparks h))^2)^2 := by
  rw [cofDot_eq, ← mul_assoc (3*Real.pi) h.sum (bulb h)]
  exact scalar hx hy hz ht

theorem cleaned (nominal : Nominal) (shifts : Shifts) (screened : Screened)
    (scalar : Scalar) : Cleaned := by
  intro e b E v i j k u w l y hr hl hc
  dsimp only
  intro band
  obtain ⟨z, hz, hzv, ht⟩ := band.price
  obtain ⟨hx, hy, hz', hcpos, hH⟩ := hl
  have hs : 0 < l.xyz.sum := add_pos (add_pos hx hy) hz'
  have hb : 0 < bulb l.xyz := mul_pos (mul_pos hx hy) hz'
  have hC := mul_pos hs hb
  have hbound : 6*Real.pi*(l.xyz.sum*bulb l.xyz) ≤ l.H := by
    rw [← mul_assoc]
    refine le_trans ?_ hH
    gcongr
    exact pi_ceiling
  have hHpos := lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) Real.pi_pos) hC) hbound
  dsimp only [clean] at hc
  have upper := screened hcpos hHpos hC hbound hz hzv band.max hc
  let r := groundR e i j k
  let a := groundA e w.P i j k r
  let h := turn (lam i.s e w.P v E k.t b) (j.s-b/2) k.t w.P v E b
  have step := shifts r a (lights l.xyz) (sparks l.xyz) y h
  rw [eval_turn, eval_turn, baseD_eq nominal hr, ← step.1, ← step.2] at upper
  have lower := price_bound scalar (r := r.add y) (h := l.xyz) hx hy hz' ht
  rw [off_eq e w.P v E b i j k r y] at lower
  exact (not_lt_of_ge lower) upper

end Boost.Chord
