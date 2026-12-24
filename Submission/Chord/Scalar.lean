/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Attack

noncomputable section
open scoped Matrix

namespace Boost.Chord

private theorem nu_expand {h x : ℝ} (hh : 0 < h) (hx : 0 < x) :
    nu h x = ((1/x)^2 + (1/x)*(1/h) + (1/h)^2)/10 := by
  unfold nu
  field_simp

private theorem mu_expand {h x y : ℝ} (hh : 0 < h) (hx : 0 < x) (hy : 0 < y) :
    mu h x y = ((1/x)*(1/y) + (1/x)*(1/h) + (1/y)*(1/h) + 2*(1/h)^2)/10 := by
  unfold mu
  field_simp
  ring

set_option maxHeartbeats 1500000 in
private theorem moment_expand (l m n u v w X Y Z H : ℝ) :
    let C := !![X,0,0,H; 0,Y,0,H; 0,0,Z,H]
    moment (Cᵀ * !![l,w,v; w,m,u; v,u,n] * C) =
      l*((X^2 + X*H + H^2)/10) + m*((Y^2 + Y*H + H^2)/10) + n*((Z^2 + Z*H + H^2)/10) +
      u*((Y*Z + Y*H + Z*H + 2*H^2)/10) + v*((X*Z + X*H + Z*H + 2*H^2)/10) +
      w*((X*Y + X*H + Y*H + 2*H^2)/10) := by
  simp [moment, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

private theorem cols_expand (h : Fin 3 → ℝ) :
    let H := 1/(h 0 + h 1 + h 2)
    cols h = !![1/h 0,0,0,H; 0,1/h 1,0,H; 0,0,1/h 2,H] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cols, Fin.sum_univ_three]

private theorem adj_expand (r s t a b c : ℝ) :
    (!![r,c,b; c,s,a; b,a,t]).adjugate =
      !![s*t-a*a, a*b-t*c, a*c-s*b;
         a*b-t*c, r*t-b*b, b*c-r*a;
         a*c-s*b, b*c-r*a, r*s-c*c] := by
  rw [Matrix.adjugate_fin_three_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem dual_expand (r s t a b c : ℝ) (h : Fin 3 → ℝ) (hp : ∀ i, 0 < h i) :
    dual !![r,c,b; c,s,a; b,a,t] h = dual3 r s t a b c (h 0) (h 1) (h 2) := by
  have hh := add_pos (add_pos (hp 0) (hp 1)) (hp 2)
  dsimp only [dual, dual3, dot3]
  rw [adj_expand, cols_expand, moment_expand, nu_expand hh (hp 0), nu_expand hh (hp 1),
    nu_expand hh (hp 2), mu_expand hh (hp 1) (hp 2), mu_expand hh (hp 0) (hp 2),
    mu_expand hh (hp 0) (hp 1)]

private theorem det_expand (r s t a b c : ℝ) :
    (!![r,c,b; c,s,a; b,a,t]).det = det3 r s t a b c := by
  simp [Matrix.det_fin_three, det3]
  ring

theorem test_iff_scalar (r s t p q d v : ℝ) :
    test (lengths r s t p q d) v ↔ ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
      let a := (s+t-p)/2
      let b := (t+r-q)/2
      let c := (r+s-d)/2
      (det3 r s t a b c)^3 ≤ (3*Real.pi*(x+y+z)*(x*y*z)*v*(dual3 r s t a b c x y z)^2)^2 := by
  unfold test lengths
  dsimp only
  rw [det_expand]
  constructor
  · intro ht x y z hx hy hz
    have hp : ∀ i, 0 < ![x,y,z] i := by
      intro i
      fin_cases i
      · exact hx
      · exact hy
      · exact hz
    specialize ht ![x,y,z] hp
    rw [Fin.sum_univ_three, Fin.prod_univ_three, dual_expand _ _ _ _ _ _ _ hp] at ht
    exact ht
  · intro ht h hp
    rw [Fin.sum_univ_three, Fin.prod_univ_three, dual_expand _ _ _ _ _ _ _ hp]
    exact ht _ _ _ (hp 0) (hp 1) (hp 2)

theorem scalar : Scalar := by
  intro r s t p q d v x y z hx hy hz ht
  exact (test_iff_scalar r s t p q d v).mp ht x y z hx hy hz

private theorem dual_swap (r s t a b c x y z : ℝ) :
    dual3 s r t b a c x y z = dual3 r s t a b c y x z := by
  have hs : ∀ h, mu h x y = mu h y x := by
    intro h
    unfold mu
    congr 1 <;> ring
  dsimp only [dual3, dot3]
  rw [add_comm y x, hs]
  ring

theorem flip_test : Flip := by
  intro r s t p q d v ht
  rw [test_iff_scalar]
  intro x y z hx hy hz
  have hv := scalar hy hx hz ht
  have hd : ∀ a b c, det3 s r t b a c = det3 r s t a b c := by
    intros
    unfold det3
    ring
  dsimp only at hv ⊢
  rw [add_comm r t, add_comm t s, add_comm s r, hd, dual_swap, add_comm x y, mul_comm x y]
  exact hv

end Boost.Chord
