/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Attack
import Submission.Chord.Valid

noncomputable section
namespace Boost.Chord
namespace ChooseProof

variable {e Q : ℝ} {i j k : Leg} {a b c : Tip} {p : Plan}

private lemma rotate (h : Rule e i j k) : Rule e j k i := by
  refine ⟨h.pos, ?_, ?_, h.tj, h.tk, h.ti, h.uj, h.uk, h.ui, ?_, ?_, h.mi, h.fj, h.fk, h.fi⟩
  · linarith only [h.total]
  · linarith only [h.cap]
  · rw [h.mj, add_comm i.f]
  · rw [h.mk', add_comm i.f]

private lemma cycleScene (s : Scene e Q i j k a b c) : Scene e Q j k i b c a := by
  refine ⟨?_, s.rj, s.rk, s.ri, s.pj, s.pk, s.pi⟩
  linarith only [s.avg]

private lemma loss (r : Res e Q i j k a b c) : 0 ≤ a.E := by
  rw [r.loss]
  exact sub_nonneg.mpr (pow_le_pow_left₀ r.d0 r.ds 2)

private lemma cost (h : Rule e i j k) (s : Scene e Q i j k a b c) :
    0 ≤ a.x ∧ i.f*a.U ≤ a.x ∧ ∀ L : ℝ, a.x ≤ L*j.t*k.t*i.f^2 → a.E ≤ L := by
  have hu := (valid h s).1
  have hp := mul_pos (mul_pos h.uj h.uk) (pow_pos h.fi 2)
  have hU := mul_nonneg h.fi.le hu
  rw [s.ri.cost]
  have hE := mul_nonneg hp.le (loss s.ri)
  refine ⟨add_nonneg hU hE, le_add_of_nonneg_right hE, ?_⟩
  intro L hx
  apply le_of_mul_le_mul_left _ hp
  linarith only [hU, hx]

private lemma cross {x f u v w y z : ℝ} (hf : 0 < f) (hu : 0 ≤ u) (hv : 0 < v)
    (hx : x = f*u+y*z*f^2*w) : y*z*(v+f)*w ≤ x/f+x*v/f^2 := by
  rw [hx]
  field_simp
  nlinarith only [mul_nonneg hu (add_pos hv hf).le]

set_option maxHeartbeats 800000 in
private lemma dbound (h : Rule e i j k) (s : Scene e Q i j k a b c) :
    i.t*(i.f*j.t*k.t*e-2*a.D) ≤ a.x/i.f+b.x*i.f/j.f^2+c.x*i.f/k.f^2 := by
  obtain ⟨_, ub, uc, eq, rad, _⟩ := valid h s
  have ra : a.r = nom e Q i j k + (a.x/i.f-b.x/j.f-c.x/k.f)/i.t := by
    rw [rad, ← eq, nom, nom]
    ring
  have rb := cross h.fj ub h.fi s.rj.cost
  have rc := cross h.fk uc h.fi s.rk.cost
  rw [s.ri.dd, ra, nom, h.mj, h.mk']
  rw [s.rj.loss] at rb
  rw [s.rk.loss] at rc
  linear_combination rb + rc + mul_div_cancel₀ (a.x/i.f-b.x/j.f-c.x/k.f) h.ui.ne'

private lemma coeff {x f u v : ℝ} (hx : 0 ≤ x) (hf : 0 < f) (hu : 0 < u) (huv : u ≤ v) :
    x*f/v^2 ≤ x*f/u^2 :=
  div_le_div_of_nonneg_left (mul_nonneg hx hf.le) (pow_pos hu 2) (pow_le_pow_left₀ hu.le huv 2)

private lemma secBound (h : Rule e i j k) (s : Scene e Q i j k a b c) (fit : Fit e i j k p)
    (sum : a.x+b.x+c.x < p.g) (xa : 0 ≤ a.x) (xc : 0 ≤ c.x) : p.sec ≤ c.D := by
  have bound := dbound (rotate (rotate h)) (cycleScene (cycleScene s))
  have ha := coeff xa h.fk h.fj (fit.ord.trans fit.ord')
  have hc := coeff xc h.fk h.fj fit.ord
  rw [show c.x*k.f/k.f^2 = c.x/k.f by have := h.fk; field_simp] at hc
  have hs := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right sum.le h.fk.le)
    (sq_nonneg j.f)
  have hd : k.f*i.t*j.t*e-2*c.D ≤ p.g*k.f/(j.f^2*k.t) := by
    rw [← div_div, le_div_iff₀ h.uk]
    linear_combination bound + ha + hc + hs
  linarith only [hd, fit.sec]

private def line (e : ℝ) (i j k : Leg) (p : Plan) (x : ℝ) :=
  j.f*i.t*k.t*e-(x+(p.g-x)*(j.f/k.f)^2)/(j.f*j.t)

private lemma lineBound (h : Rule e i j k) (s : Scene e Q i j k a b c) (fit : Fit e i j k p)
    (sum : a.x+b.x+c.x < p.g) (xa : 0 ≤ a.x) : line e i j k p b.x ≤ 2*b.D := by
  have bound := dbound (rotate h) (cycleScene s)
  have ha := coeff xa h.fj h.fk fit.ord'
  have hs := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right sum.le h.fj.le)
    (sq_nonneg k.f)
  unfold line
  rw [sub_le_comm, ← div_div, le_div_iff₀ h.uj]
  rw [show (b.x+(p.g-b.x)*(j.f/k.f)^2)/j.f = b.x/j.f+(p.g-b.x)*j.f/k.f^2 by
    have := h.fj; have := h.fk; field_simp]
  linear_combination bound + ha + hs

set_option maxHeartbeats 800000 in
private lemma interpolate (h : Rule e i j k) (fit : Fit e i j k p) (x : ℝ)
    (lo : p.h ≤ x) (hi : x ≤ p.g) :
    2*(p.g-x) ≤ (p.da*i.f+p.dc*k.f)*line e i j k p x := by
  have endpt : 0 ≤ line e i j k p p.g := by
    unfold line
    rw [sub_self, zero_mul, add_zero, sub_nonneg, div_le_iff₀ (mul_pos h.fj h.uj)]
    linarith only [fit.pos]
  have scale := add_pos (mul_pos fit.da h.fi) (mul_pos fit.dc h.fk)
  have right := mul_nonneg scale.le endpt
  apply le_of_mul_le_mul_left _ (sub_pos.mpr fit.hg)
  unfold line at right ⊢
  linear_combination mul_le_mul_of_nonneg_left fit.split (sub_nonneg.mpr hi) +
    mul_le_mul_of_nonneg_left right (sub_nonneg.mpr lo)

private lemma choose (h : Rule e i j k) (s : Scene e Q i j k a b c) (fit : Fit e i j k p)
    (sum : a.x+b.x+c.x < p.g) (lo : p.h ≤ b.x) : a.U < p.da*b.D ∨ c.U < p.dc*b.D := by
  obtain ⟨xa, ua, _⟩ := cost h s
  obtain ⟨xc, uc, _⟩ := cost (rotate (rotate h)) (cycleScene (cycleScene s))
  have hi : b.x ≤ p.g := by linarith only [xa, xc, sum]
  have hl := interpolate h fit b.x lo hi
  have scale := add_pos (mul_pos fit.da h.fi) (mul_pos fit.dc h.fk)
  have hd := hl.trans (mul_le_mul_of_nonneg_left (lineBound h s fit sum xa) scale.le)
  by_contra! bad
  linarith only [sum, ua, uc, hd, mul_le_mul_of_nonneg_left bad.1 h.fi.le,
    mul_le_mul_of_nonneg_left bad.2 h.fk.le]

set_option maxHeartbeats 1200000 in
private lemma probe (h : Rule e i j k) (s : Scene e Q i j k a b c)
    {l r M R L : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (hlk : l < k.t) (hrj : r < j.t)
    (cut : a.E ≤ L) (strict : 2*(a.U-r*b.D-l*c.D) < i.m*(M-R*a.E)) :
    ∃ x y, Shot e j k i ⟨l,r,M,R,L,false⟩ b.r c.r a.r x y a.d := by
  obtain ⟨u,v,hu0,hu,hv0,hv,peri,ineq,price⟩ :=
    s.pi (j.t-r) (k.t-l) (sub_pos.mpr hrj) (sub_pos.mpr hlk)
  have hm : 0 < i.m := h.mi.symm ▸ mul_pos h.ui (add_pos h.fj h.fk)
  refine ⟨j.s-u, k.s-v, sub_nonneg.mpr (hu.trans s.rj.ds), sub_le_self _ hu0,
    sub_nonneg.mpr (hv.trans s.rk.ds), sub_le_self _ hv0, s.ri.d0, s.ri.ds,
    s.ri.loss ▸ cut, by simp, ?_, ?_, ?_⟩
  · linarith only [peri, h.total]
  · change (k.t-l)*(j.s-u)*(2*j.s-(j.s-u))+(j.t-r)*(k.s-v)*(2*k.s-(k.s-v)) <
      j.t*k.t*(e-(i.s^2-a.d^2)/i.t)+M-R*(i.s^2-a.d^2)
    rw [← s.ri.loss]
    apply lt_of_mul_lt_mul_left _ hm.le
    rw [show b.d^2 = j.s^2-b.E by linarith only [s.rj.loss],
        show c.d^2 = k.s^2-c.E by linarith only [s.rk.loss]] at ineq
    linear_combination ineq + strict - 2*s.ri.gap +
      mul_nonneg hm.le (add_nonneg (mul_nonneg hl (loss s.rj)) (mul_nonneg hr (loss s.rk))) -
      i.m*k.t * mul_div_cancel₀ b.E h.uj.ne' - i.m*j.t * mul_div_cancel₀ c.E h.uk.ne'
  · rw [sub_sub_cancel, sub_sub_cancel,
        show j.s-u+(k.s-v)-e+(i.s-a.d) = 2-(u+v+a.d) by linarith only [h.total]]
    exact price

private lemma forward {l r M R L x y d : ℝ} {order : Bool}
    (shot : Shot e i j k ⟨l,r,M,R,L,false⟩ a.r b.r c.r x y d)
    (ord : order = true → y ≤ x) : Aim e i j k ⟨l,r,M,R,L,order⟩ a.r b.r c.r :=
  ⟨x,y,d,shot.nonneg,shot.side,shot.nonneg',shot.side',shot.base,shot.below,shot.cut,
    ord,shot.peri,shot.chord,shot.price⟩

private lemma backward (flip : Flip) {l r M R L x y d : ℝ} {order : Bool}
    (shot : Shot e i j k ⟨l,r,M,R,L,false⟩ a.r b.r c.r x y d)
    (ord : order = true → x ≤ y) : Aim e j i k ⟨r,l,M,R,L,order⟩ b.r a.r c.r := by
  refine ⟨y,x,d,shot.nonneg',shot.side',shot.nonneg,shot.side,shot.base,shot.below,shot.cut,
    ord,?_,?_,?_⟩
  · rw [add_comm y x]; exact shot.peri
  · rw [add_comm, mul_comm j.t i.t]; exact shot.chord
  · rw [add_comm y x]; exact flip _ _ _ _ _ _ _ shot.price

private lemma small (h : Rule e i j k) (s : Scene e Q i j k a b c) (fit : Fit e i j k p)
    (sum : a.x+b.x+c.x < p.g) (lt : b.x < p.h) :
    2*(b.U-p.db*c.D-0*a.D) < j.m*(p.M-(2*i.t*k.t*j.f/j.m)*b.E) := by
  have hm : 0 < j.m := h.mj.symm ▸ mul_pos h.uj (add_pos h.fi h.fk)
  have ha := (cost h s).1
  have hc := (cost (rotate (rotate h)) (cycleScene (cycleScene s))).1
  have hs := mul_le_mul_of_nonneg_left (secBound h s fit sum ha hc) fit.db.le
  have hx : b.U+i.t*k.t*j.f*b.E < p.h/j.f := by
    rw [lt_div_iff₀ h.fj]
    rw [s.rj.cost] at lt
    linarith only [lt]
  rw [mul_sub j.m, ← mul_assoc j.m, mul_div_cancel₀ _ hm.ne']
  linarith only [fit.M, hx, hs]

end ChooseProof

open ChooseProof

theorem attack (flip : Flip) : Attack := by
  intro e Q i j k a b c p h s fit total
  have h' := rotate h
  have s' := cycleScene s
  have h'' := rotate h'
  have s'' := cycleScene s'
  have sum : a.x+b.x+c.x < p.g := (valid h s).2.2.2.1 ▸ total
  obtain ⟨xa, _, ca⟩ := cost h s
  obtain ⟨xb, _, cb⟩ := cost h' s'
  obtain ⟨xc, _, cc⟩ := cost h'' s''
  rcases lt_or_ge b.x p.h with lt | ge
  · have cut := cb p.L1 (by linarith only [lt, fit.L1])
    obtain ⟨x,y,shot⟩ := probe h' s' (le_refl 0) fit.db.le h.ui fit.hj cut
      (small h s fit sum lt)
    rcases le_total x y with ord | ord
    · exact Or.inr (Or.inr (Or.inl (backward flip shot (fun _ => ord))))
    · exact Or.inr (Or.inr (Or.inr (forward shot (fun _ => ord))))
  · rcases choose h s fit sum ge with ua | uc
    · have cut := ca p.L0 (by linarith only [sum, xb, xc, fit.L0])
      obtain ⟨x,y,shot⟩ := probe h s (M := 0) (R := 0) (le_refl 0) fit.da.le h.uk fit.hk cut
        (by linarith only [ua])
      exact Or.inl (backward flip shot (by simp))
    · have cut := cc p.L2 (by linarith only [sum, xa, xb, fit.L2])
      obtain ⟨x,y,shot⟩ := probe h'' s'' (M := 0) (R := 0) fit.dc.le (le_refl 0) fit.hi h.ui cut
        (by linarith only [uc])
      exact Or.inr (Or.inl (forward shot (by simp)))

end Boost.Chord
