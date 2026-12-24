/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Defend
import Submission.Chord.Origin
import Submission.Chord.Screened

noncomputable section
namespace Boost.Chord

def value (r a u o : Triple) (c H P : ℝ) :=
  3*c*discr r a - c^3 - H*P*(cofDot r a u o)^2

def Triple.scale (s : ℝ) (v : Triple) : Triple := ⟨s*v.x,s*v.y,s*v.z⟩

def midU (r₁ a₁ r₂ a₂ u o : Triple) (c H P : ℝ) : Triple :=
  let r := (r₁.add r₂).half
  let a := (a₁.add a₂).half
  let s := cofDot r₁ a₁ u o + cofDot r₂ a₂ u o
  (Triple.scale (3*c) (gradD r a)).sub (Triple.scale (H*P*s) (gradS r a u o))

def endY (i j k : Leg) (g : ℝ) (p : Bool) :=
  change i j k (if p then ⟨0,0,g⟩ else ⟨0,g,0⟩)

def endValue (e g : ℝ) (i j k : Leg) (w : Edge) (l : Lamp) (p : Bool) :=
  let d := groundR e i j k
  let a := groundA e w.P i j k d
  let z := endY i j k g p
  value (d.add z) (a.add z.nbr.half) (lights l.xyz) (sparks l.xyz) l.c l.H w.P

def hingeU (e g : ℝ) (i j k : Leg) (w : Edge) (l : Lamp) (p : Bool) (x : Triple) :=
  let d := groundR e i j k
  let a := groundA e w.P i j k d
  let z := endY i j k g p
  let y := change i j k x
  midU (d.add z) (a.add z.nbr.half) (d.add y) (a.add y.nbr.half)
    (lights l.xyz) (sparks l.xyz) l.c l.H w.P

def costs (i j k : Leg) (U : Triple) : Triple :=
  let a := U.x/i.t
  let b := U.y/j.t
  let c := U.z/k.t
  ⟨U.sum+(a-b-c)/i.f,U.sum+(b-c-a)/j.f,U.sum+(c-a-b)/k.f⟩

def cheapest (i j k : Leg) (p : Bool) (U : Triple) : Prop :=
  let d := costs i j k U
  if p then d.z ≤ 0 ∧ d.z ≤ d.x ∧ d.z ≤ d.y
  else d.y ≤ 0 ∧ d.y ≤ d.x ∧ d.y ≤ d.z

private theorem dot_change (i j k : Leg) (U x : Triple) :
    U.dot (change i j k x) = x.dot (costs i j k U) := by
  dsimp only [costs, change, wave, Triple.sum, Triple.dot]
  simp only [div_eq_mul_inv]
  ring

private theorem dot_lower {g : ℝ} {x : Triple} (hx : Sane g x) (d : Triple) (t : ℝ)
    (ht : t ≤ 0) (ha : t ≤ d.x) (hb : t ≤ d.y) (hc : t ≤ d.z) : g*t ≤ x.dot d := by
  refine (mul_le_mul_of_nonpos_right hx.h ht).trans ?_
  rw [Triple.sum, add_mul, add_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha hx.hx)
    (mul_le_mul_of_nonneg_left hb hx.hy)) (mul_le_mul_of_nonneg_left hc hx.hz)

theorem cheapest.le {i j k : Leg} {p : Bool} {U x : Triple} {g : ℝ}
    (h : cheapest i j k p U) (hx : Sane g x) :
    U.dot (endY i j k g p) ≤ U.dot (change i j k x) := by
  rw [endY, dot_change, dot_change]
  cases p <;> simp only [cheapest, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · simpa only [Triple.dot, zero_mul, zero_add, add_zero] using
      dot_lower hx (costs i j k U) _ h.1 h.2.1 le_rfl h.2.2
  · simpa only [Triple.dot, zero_mul, zero_add, add_zero] using
      dot_lower hx (costs i j k U) _ h.1 h.2.1 h.2.2 le_rfl

private theorem shifts_zero (r a u o y : Triple) :
    let f := r.add y.half
    let q := a.add y.nbr.half.half
    discr (r.add y) (a.add y.nbr.half) = discr r a + (gradD f q).dot y ∧
    cofDot (r.add y) (a.add y.nbr.half) u o = cofDot r a u o + (gradS f q u o).dot y := by
  have hz (v : Triple) : v.add ⟨0,0,0⟩ = v := by simp [Triple.add]
  have hd (v : Triple) : v.dot ⟨0,0,0⟩ = 0 := by simp [Triple.dot]
  simpa only [hz, hd, add_zero] using shifts r a u o y ⟨0,0,0⟩

private theorem dot_midU (r₁ a₁ r₂ a₂ u o y : Triple) (c H P : ℝ) :
    let r := (r₁.add r₂).half
    let a := (a₁.add a₂).half
    (midU r₁ a₁ r₂ a₂ u o c H P).dot y = 3*c*(gradD r a).dot y -
      H*P*(cofDot r₁ a₁ u o + cofDot r₂ a₂ u o)*(gradS r a u o).dot y := by
  dsimp only [midU, Triple.dot, Triple.scale, Triple.sub]
  ring

theorem value_sub (d a u o z y : Triple) (c H P : ℝ) :
    let r₁ := d.add z
    let a₁ := a.add z.nbr.half
    let r₂ := d.add y
    let a₂ := a.add y.nbr.half
    value r₂ a₂ u o c H P - value r₁ a₁ u o c H P =
      (midU r₁ a₁ r₂ a₂ u o c H P).dot (y.sub z) := by
  intro r₁ a₁ r₂ a₂
  have hr : r₁.add (y.sub z) = r₂ := by
    dsimp only [r₁, r₂, Triple.add, Triple.sub]
    congr 1 <;> ring
  have ha : a₁.add (y.sub z).nbr.half = a₂ := by
    dsimp only [a₁, a₂, Triple.add, Triple.sub, Triple.nbr, Triple.half]
    congr 1 <;> ring
  have avg (v b : Triple) : v.add b.half = (v.add (v.add b)).half := by
    dsimp only [Triple.add, Triple.half]
    congr 1 <;> ring
  have step := shifts_zero r₁ a₁ u o (y.sub z)
  dsimp only at step
  rw [avg r₁ (y.sub z), avg a₁ (y.sub z).nbr.half, hr, ha] at step
  rw [dot_midU, value, value, step.1, step.2]
  ring

private theorem baseD_hinge {e : ℝ} {i j k : Leg} (hr : Rule e i j k) (P : ℝ) :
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
  change det3 r.x r.y r.z (a.x-g) a.y a.z + g*(2*(cofOff r a).x+r.x*g) = discr r a
  dsimp only [discr, det3, cofOff, Triple.sub, Triple.cross, Triple.hadamard]
  ring

theorem hinge {e g : ℝ} {i j k : Leg} {x : Triple} {w : Edge} {l : Lamp} {p : Bool}
    (hr : Rule e i j k) (hx : Sane g x) (hval : 0 < endValue e g i j k w l p)
    (hmin : cheapest i j k p (hingeU e g i j k w l p x)) :
    let y := change i j k x
    let d := groundR e i j k
    let a := groundA e w.P i j k d
    let u := lights l.xyz
    let o := sparks l.xyz
    let f := d.add y.half
    let q := a.add y.nbr.half.half
    0 < 3*l.c*(baseD e w.P i j k d a+(gradD f q).dot y)-l.c^3-
      l.H*w.P*(cofDot d a u o+(gradS f q u o).dot y)^2 := by
  intro y d a u o f q
  have step := shifts_zero d a u o y
  rw [baseD_hinge hr, ← step.1, ← step.2]
  refine lt_of_lt_of_le hval (sub_nonneg.mp ?_)
  change 0 ≤ value (d.add y) (a.add y.nbr.half) u o l.c l.H w.P -
    value (d.add (endY i j k g p)) (a.add (endY i j k g p).nbr.half) u o l.c l.H w.P
  rw [value_sub]
  have lin (v b t : Triple) : v.dot (b.sub t) = v.dot b - v.dot t := by
    dsimp only [Triple.dot, Triple.sub]
    ring
  rw [lin]
  exact sub_nonneg.mpr (hmin.le hx)

end Boost.Chord
