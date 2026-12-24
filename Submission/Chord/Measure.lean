/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Nominal

noncomputable section
namespace Boost.Chord

structure Trend where
  ref : ℝ
  dv : ℝ
  de : ℝ
  db : ℝ

def trend (ref lam eta tk : ℝ) (u : Triple) : Trend :=
  ⟨ref, u.x*lam, u.z/2-u.x*lam/tk, u.y*eta-u.x*lam⟩

def Trend.eval (a : Trend) (gap E b : ℝ) := a.ref-a.dv*gap+a.de*E+a.db*b

def screen (D S : Trend) (c H b E v : ℝ) (w : Edge) :=
  let base := 3*c*D.ref-c^3-H*w.P*S.ref^2
  let rest := H*(v-w.K*E)*(S.ref+S.eval (w.P-v) E b)
  let slopeV := H*S.ref^2+rest*S.dv-3*c*D.dv
  let slopeE := 3*c*D.de+w.Z*slopeV+H*w.K*S.ref^2-rest*S.de
  let slopeB := 3*c*D.db+w.Y*slopeV-rest*S.db
  0 ≤ slopeV ∧ 0 < base+slopeE*E+slopeB*b

def Screened : Prop := ∀ {D S : Trend} {c H b E v C y : ℝ} {w : Edge},
  0 < c → 0 < H → 0 < C → 6*Real.pi*C ≤ H →
  0 ≤ y → y ≤ v-w.K*E → v+w.Y*b+w.Z*E ≤ w.P →
  screen D S c H b E v w →
  (3*Real.pi*C*y*(S.eval (w.P-v) E b)^2)^2 < (D.eval (w.P-v) E b)^3

structure Lamp where
  xyz : Triple
  c : ℝ
  H : ℝ

def bulb (h : Triple) := h.x*h.y*h.z
def capPi : ℝ := 314159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808652/10^110
def Lamp.shines (l : Lamp) := 0 < l.xyz.x ∧ 0 < l.xyz.y ∧ 0 < l.xyz.z ∧ 0 < l.c ∧
  (6*capPi*l.xyz.sum)*bulb l.xyz ≤ l.H
def lights (h : Triple) : Triple := ⟨nu h.sum h.x,nu h.sum h.y,nu h.sum h.z⟩
def sparks (h : Triple) : Triple := ⟨mu h.sum h.y h.z,mu h.sum h.x h.z,mu h.sum h.x h.y⟩
def square (x : ℝ) := x*x

def groundR (e : ℝ) (i j k : Leg) : Triple := ⟨norm e i j k,norm e j k i,norm e k i j⟩

def groundA (e P : ℝ) (i j k : Leg) (r : Triple) : Triple :=
  ⟨(r.y+r.z-(i.s-e-P)^2)/2,(r.z+r.x-j.s^2)/2,(r.x+r.y-k.s^2)/2⟩

def baseD (e P : ℝ) (i j k : Leg) (r a : Triple) :=
  let gap := (i.s-e-P/2)*P
  vol e i j k + gap*(2*(cofOff r a).x+r.x*gap)

def wave (u n : ℝ) (q : Leg) := n+u/q.t
def change (i j k : Leg) (x : Triple) : Triple :=
  let u := x.x/i.f
  let v := x.y/j.f
  let w := x.z/k.f
  ⟨wave (u-v-w) x.sum i,wave (v-w-u) x.sum j,wave (w-u-v) x.sum k⟩

def lam (si e P v E tk b : ℝ) := si-e-P+((P-v)+E/tk+b)/2
def turn (la eta tk P v E b : ℝ) : Triple := ⟨-la*((P-v)+E/tk+b),eta*b,E/2⟩

def clean (e : ℝ) (i j k : Leg) (w : Edge) (l : Lamp) (y : Triple) (b E v : ℝ) :=
  let d := groundR e i j k
  let a := groundA e w.P i j k d
  let u := lights l.xyz
  let o := sparks l.xyz
  let shift := y.nbr.half
  let f := d.add y.half
  let q := a.add shift.half
  let r := d.add y
  let m := a.add shift
  let la := lam i.s e w.P v E k.t b
  let eta := j.s-b/2
  let h := turn la eta k.t w.P v E b
  let D := trend (baseD e w.P i j k d a+(gradD f q).dot y) la eta k.t (moveD r m h)
  let S := trend (cofDot d a u o+(gradS f q u o).dot y) la eta k.t (moveS r m u o h)
  screen D S l.c l.H b E v w

def Cleaned : Prop := ∀ {e b E v : ℝ} {i j k : Leg} {u : Tilt} {w : Edge} {l : Lamp}
    {y : Triple}, Rule e i j k → l.shines → clean e i j k w l y b E v →
    let q := (groundR e i j k).add y
    ¬ Band e i j k u w q.x q.y q.z b E v

end Boost.Chord
