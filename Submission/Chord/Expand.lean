/- Modified to check homogeneous polynomials on a two-variable slice. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Cover
import Submission.Chord.Guardrail

/-!
Nonnegativity on the nonnegative orthant by coefficients. A polynomial expression in `s`, `t`, `u` with integer
constants is expanded into dense coefficient lists; when every coefficient is nonnegative, the expression is
nonnegative wherever `s`, `t`, `u` are. The kernel runs the expansion (`decide +kernel`), so a proof of `cone` or
`road` is one small term.
-/

namespace Boost.Chord.Mirror.Expand

section Lists

variable {α : Type}

/-- Coefficientwise sum of two dense coefficient lists. -/
def ladd (f : α → α → α) : List α → List α → List α
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => f a b :: ladd f p q

/-- Product of two dense coefficient lists, from the sum, product and zero of the coefficients. -/
def lmul (f m : α → α → α) (z : α) : List α → List α → List α
  | [], _ => []
  | a :: p, q => ladd f (q.map (m a)) (z :: lmul f m z p q)

/-- The value of a dense coefficient list at `x`. -/
noncomputable def leval (e : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | a :: p => e a + x * leval e x p

theorem leval_ladd {e : α → ℝ} {f : α → α → α} (hf : ∀ a b, e (f a b) = e a + e b) (x : ℝ) :
    ∀ p q : List α, leval e x (ladd f p q) = leval e x p + leval e x q
  | [], q => by simp [ladd, leval]
  | a :: p, [] => by simp [ladd, leval]
  | a :: p, b :: q => by
    simp only [ladd, leval, hf, leval_ladd hf x p q]
    ring

theorem leval_map {e : α → ℝ} {g : α → α} {k : ℝ} (hg : ∀ a, e (g a) = k * e a) (x : ℝ) :
    ∀ p : List α, leval e x (p.map g) = k * leval e x p
  | [] => by simp [leval]
  | a :: p => by
    simp only [List.map, leval, hg, leval_map hg x p]
    ring

theorem leval_lmul {e : α → ℝ} {f m : α → α → α} {z : α} (hf : ∀ a b, e (f a b) = e a + e b)
    (hm : ∀ a b, e (m a b) = e a * e b) (hz : e z = 0) (x : ℝ) :
    ∀ p q : List α, leval e x (lmul f m z p q) = leval e x p * leval e x q
  | [], q => by simp [lmul, leval]
  | a :: p, q => by
    simp only [lmul, leval_ladd hf x, leval_map (hm a) x, leval, hz, leval_lmul hf hm hz x p q]
    ring

theorem leval_nonneg {e : α → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    ∀ p : List α, (∀ a ∈ p, 0 ≤ e a) → 0 ≤ leval e x p
  | [], _ => by simp [leval]
  | a :: p, h => by
    simp only [leval]
    exact add_nonneg (h a (by simp))
      (mul_nonneg hx (leval_nonneg hx p (fun b hb => h b (List.mem_cons_of_mem a hb))))

end Lists

/-- Polynomials in `u`, in `t` over those, and in `s` over those. -/
abbrev P1 := List Int
abbrev P2 := List P1
abbrev P3 := List P2

def add1 : P1 → P1 → P1 := ladd (· + ·)
def mul1 : P1 → P1 → P1 := lmul (· + ·) (· * ·) 0
def neg1 : P1 → P1 := List.map (- ·)
def add2 : P2 → P2 → P2 := ladd add1
def mul2 : P2 → P2 → P2 := lmul add1 mul1 []
def neg2 : P2 → P2 := List.map neg1
def add3 : P3 → P3 → P3 := ladd add2
def mul3 : P3 → P3 → P3 := lmul add2 mul2 []
def neg3 : P3 → P3 := List.map neg2

noncomputable def e1 (u : ℝ) : P1 → ℝ := leval (fun k : Int => (k : ℝ)) u
noncomputable def e2 (t u : ℝ) : P2 → ℝ := leval (e1 u) t
noncomputable def e3 (s t u : ℝ) : P3 → ℝ := leval (e2 t u) s

theorem e1_add (u : ℝ) (p q : P1) : e1 u (add1 p q) = e1 u p + e1 u q :=
  leval_ladd (fun a b => Int.cast_add a b) u p q
theorem e1_mul (u : ℝ) (p q : P1) : e1 u (mul1 p q) = e1 u p * e1 u q :=
  leval_lmul (fun a b => Int.cast_add a b) (fun a b => Int.cast_mul a b) Int.cast_zero u p q
theorem e1_neg (u : ℝ) (p : P1) : e1 u (neg1 p) = -e1 u p := by
  rw [neg_eq_neg_one_mul]
  exact leval_map (fun a => by push_cast; ring) u p
theorem e1_nil (u : ℝ) : e1 u [] = 0 := rfl

theorem e2_add (t u : ℝ) (p q : P2) : e2 t u (add2 p q) = e2 t u p + e2 t u q :=
  leval_ladd (e1_add u) t p q
theorem e2_mul (t u : ℝ) (p q : P2) : e2 t u (mul2 p q) = e2 t u p * e2 t u q :=
  leval_lmul (e1_add u) (e1_mul u) (e1_nil u) t p q
theorem e2_neg (t u : ℝ) (p : P2) : e2 t u (neg2 p) = -e2 t u p := by
  rw [neg_eq_neg_one_mul]
  exact leval_map (fun a => by rw [e1_neg]; ring) t p
theorem e2_nil (t u : ℝ) : e2 t u [] = 0 := rfl

theorem e3_add (s t u : ℝ) (p q : P3) : e3 s t u (add3 p q) = e3 s t u p + e3 s t u q :=
  leval_ladd (e2_add t u) s p q
theorem e3_mul (s t u : ℝ) (p q : P3) : e3 s t u (mul3 p q) = e3 s t u p * e3 s t u q :=
  leval_lmul (e2_add t u) (e2_mul t u) (e2_nil t u) s p q
theorem e3_neg (s t u : ℝ) (p : P3) : e3 s t u (neg3 p) = -e3 s t u p := by
  rw [neg_eq_neg_one_mul]
  exact leval_map (fun a => by rw [e2_neg]; ring) s p

/-- Polynomial expressions in `s`, `t`, `u`. -/
inductive Ex where
  | n (k : ℕ)
  | c (k : ℤ)
  | s
  | t
  | u
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  | sq (a : Ex)

namespace Ex

instance : Add Ex := ⟨Ex.add⟩
instance : Sub Ex := ⟨Ex.sub⟩
instance : Mul Ex := ⟨Ex.mul⟩

noncomputable def denote (s t u : ℝ) : Ex → ℝ
  | n k => (k : ℝ)
  | c k => (k : ℝ)
  | .s => s
  | .t => t
  | .u => u
  | add a b => denote s t u a + denote s t u b
  | sub a b => denote s t u a - denote s t u b
  | mul a b => denote s t u a * denote s t u b
  | sq a => denote s t u a ^ 2

@[simp] theorem denote_add (a b : Ex) (s t u : ℝ) : (a + b).denote s t u = a.denote s t u + b.denote s t u := rfl
@[simp] theorem denote_sub (a b : Ex) (s t u : ℝ) : (a - b).denote s t u = a.denote s t u - b.denote s t u := rfl
@[simp] theorem denote_mul (a b : Ex) (s t u : ℝ) : (a * b).denote s t u = a.denote s t u * b.denote s t u := rfl
@[simp] theorem denote_sq (a : Ex) (s t u : ℝ) : (sq a).denote s t u = a.denote s t u ^ 2 := rfl
@[simp] theorem denote_n (k : ℕ) (s t u : ℝ) : (n k).denote s t u = (k : ℝ) := rfl
@[simp] theorem denote_c (k : ℤ) (s t u : ℝ) : (c k).denote s t u = (k : ℝ) := rfl
@[simp] theorem denote_s (s t u : ℝ) : Ex.s.denote s t u = s := rfl
@[simp] theorem denote_t (s t u : ℝ) : Ex.t.denote s t u = t := rfl
@[simp] theorem denote_u (s t u : ℝ) : Ex.u.denote s t u = u := rfl

def expand : Ex → P3
  | n k => [[[(k : ℤ)]]]
  | c k => [[[k]]]
  | .s => [[], [[1]]]
  | .t => [[[], [1]]]
  | .u => [[[0, 1]]]
  | add a b => add3 (expand a) (expand b)
  | sub a b => add3 (expand a) (neg3 (expand b))
  | mul a b => mul3 (expand a) (expand b)
  | sq a => let p := expand a; mul3 p p

theorem expand_sound (s t u : ℝ) : ∀ x : Ex, e3 s t u (expand x) = denote s t u x
  | n k => by simp [expand, denote, e3, e2, e1, leval]
  | c k => by simp [expand, denote, e3, e2, e1, leval]
  | .s => by simp [expand, denote, e3, e2, e1, leval]
  | .t => by simp [expand, denote, e3, e2, e1, leval]
  | .u => by simp [expand, denote, e3, e2, e1, leval]
  | add a b => by
    simp only [expand, denote]
    rw [e3_add, expand_sound s t u a, expand_sound s t u b]
  | sub a b => by
    simp only [expand, denote]
    rw [e3_add, e3_neg, expand_sound s t u a, expand_sound s t u b, ← sub_eq_add_neg]
  | mul a b => by
    simp only [expand, denote]
    rw [e3_mul, expand_sound s t u a, expand_sound s t u b]
  | sq a => by
    simp only [expand, denote]
    rw [e3_mul, expand_sound s t u a, ← pow_two]

end Ex

/-- `true` exactly for the nonnegative integers. -/
def nn : ℤ → Bool
  | .ofNat _ => true
  | .negSucc _ => false

theorem nn_sound : ∀ k : ℤ, nn k = true → (0 : ℝ) ≤ k
  | .ofNat k, _ => by simp
  | .negSucc _, h => by simp [nn] at h

/-- Every coefficient of the expansion is nonnegative. -/
def ok (p : P3) : Bool := p.all fun q => q.all fun r => r.all nn

theorem ok_sound {p : P3} (h : ok p = true) {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 ≤ e3 s t u p := by
  simp only [ok, List.all_eq_true] at h
  refine leval_nonneg hs p fun q hq => leval_nonneg ht q fun r hr => leval_nonneg hu r fun k hk => ?_
  exact nn_sound k (h q hq r hr k hk)

theorem nonneg {x : Ex} (h : ok x.expand = true) {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 ≤ x.denote s t u := by
  rw [← Ex.expand_sound]; exact ok_sound h hs ht hu

open Ex

/- For a homogeneous expression, test the slice s = 1. This avoids a third
coefficient axis in the kernel. The face s = 0 follows by continuity. -/
namespace Ex

def slice : Ex → Ex
  | .s => .n 1
  | .add a b => .add a.slice b.slice
  | .sub a b => .sub a.slice b.slice
  | .mul a b => .mul a.slice b.slice
  | .sq a => .sq a.slice
  | a => a

def deg : Ex → ℕ
  | .s | .t | .u => 1
  | .n _ | .c _ => 0
  | .add a _ | .sub a _ => deg a
  | .mul a b => deg a + deg b
  | .sq a => deg a * 2

def homogeneous : Ex → Bool
  | .add a b | .sub a b => a.homogeneous && b.homogeneous && (a.deg == b.deg)
  | .mul a b => a.homogeneous && b.homogeneous
  | .sq a => a.homogeneous
  | _ => true

theorem rescale (s t u : ℝ) (hs : 0 < s) (p : Ex) (h : p.homogeneous = true) :
    p.denote s t u = s^p.deg * p.slice.denote 1 (t/s) (u/s) := by
  induction p with
  | n k | c k => simp [slice,deg]
  | s => simp [slice,deg]
  | t | u => simp [slice,deg]; field_simp
  | add a b ha hb =>
    simp only [homogeneous, Bool.and_eq_true, beq_iff_eq] at h
    rw [denote,ha h.1.1,hb h.1.2,slice,deg,denote,h.2,mul_add]
  | sub a b ha hb =>
    simp only [homogeneous, Bool.and_eq_true, beq_iff_eq] at h
    rw [denote,ha h.1.1,hb h.1.2,slice,deg,denote,h.2,mul_sub]
  | mul a b ha hb =>
    simp only [homogeneous, Bool.and_eq_true] at h
    rw [denote,ha h.1,hb h.2,slice,deg,denote,pow_add,mul_mul_mul_comm]
  | sq a ha =>
    rw [denote_sq,ha h,slice,deg,denote_sq,pow_mul,mul_pow]

theorem continuousFirst (p : Ex) (t u : ℝ) : Continuous (fun s => p.denote s t u) := by
  induction p with
  | n _ | c _ | t | u => exact continuous_const
  | s => exact continuous_id
  | add _ _ ha hb => exact ha.add hb
  | sub _ _ ha hb => exact ha.sub hb
  | mul _ _ ha hb => exact ha.mul hb
  | sq _ ha => exact ha.pow 2

end Ex

open Filter Topology in
theorem slice_nonneg {p : Ex} (hom : p.homogeneous = true) (cert : ok p.slice.expand = true)
    {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 ≤ p.denote s t u := by
  have pos (a : ℝ) (ha : 0 < a) : 0 ≤ p.denote a t u := by
    rw [Ex.rescale a t u ha p hom]
    exact mul_nonneg (pow_nonneg ha.le _) (nonneg cert zero_le_one
      (div_nonneg ht ha.le) (div_nonneg hu ha.le))
  have lim : Tendsto (fun a => p.denote a t u) (𝓝[>] s) (𝓝 (p.denote s t u)) :=
    (p.continuousFirst t u).continuousWithinAt
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun a ha => pos a (lt_of_le_of_lt hs ha))


/-- `poly`, term by term. -/
def polyEx (h : Rates) (eps x y z : Ex) : Ex :=
  let w := x+y+z
  let d := (y+z)*(x+z)*(x+y)
  let a := w*(y+z)-y*z
  let b := w*(x+z)-x*z
  let c := w*(x+y)-x*y
  let i := n 2*x*a
  let j := n 2*y*b
  let k := n 2*z*c
  let m := n h.a*i+n h.b*j+n h.c*k
  let r := a*b*c
  let g := (n h.K+eps)*d-n h.l*w*y*(x+z)-n h.m*w*z*(x+y)
  let l := j*k*sq (n h.u)*n h.b*n h.c+k*i*sq (n h.v)*n h.c*n h.a+i*j*sq (n h.w)*n h.a*n h.b
  let q := n 2*(b*c*sq w*x*sq (y+z)*n h.b*n h.c+c*a*sq w*y*sq (x+z)*n h.c*n h.a+
    a*b*sq w*z*sq (x+y)*n h.a*n h.b)-r*(n 2*x*y*z)*(sq (n h.a+n h.b+n h.c)-
      n 2*(sq (n h.a)+sq (n h.b)+sq (n h.c)))
  n 4*(n h.a*n h.b*n h.c)*m*r*sq g-l*q

theorem polyEx_denote (h : Rates) (eps x y z : Ex) (s t u : ℝ) :
    (polyEx h eps x y z).denote s t u =
      poly h (eps.denote s t u) (x.denote s t u) (y.denote s t u) (z.denote s t u) := by
  simp only [polyEx, poly, denote_add, denote_sub, denote_mul, denote_sq, denote_n, Nat.cast_ofNat]

/-- `gain`, term by term. -/
def gainEx (h : Rates) (x y z : Ex) : Ex :=
  let w := x+y+z
  let d := (y+z)*(x+z)*(x+y)
  let a := w*(y+z)-y*z
  let b := w*(x+z)-x*z
  let c := w*(x+y)-x*y
  let i := n 2*x*a
  let j := n 2*y*b
  let k := n 2*z*c
  let m := n h.a*i+n h.b*j+n h.c*k
  let l := j*k*sq (n h.u)*n h.b*n h.c+k*i*sq (n h.v)*n h.c*n h.a+i*j*sq (n h.w)*n h.a*n h.b
  sq m*sq d*l

theorem gainEx_denote (h : Rates) (x y z : Ex) (s t u : ℝ) :
    (gainEx h x y z).denote s t u = gain h (x.denote s t u) (y.denote s t u) (z.denote s t u) := by
  simp only [gainEx, gain, denote_add, denote_sub, denote_mul, denote_sq, denote_n, Nat.cast_ofNat]

/-- The line `p*s + q*t + r*u`. -/
def lin (p q r : ℕ) : Ex := n p*.s+n q*.t+n r*.u

def coneEx (h : Rates) (eps : ℕ) (o a b : Ray) : Ex :=
  polyEx h (n eps) (lin o.x a.x b.x) (lin o.y a.y b.y) (lin o.z a.z b.z)

theorem cone_of {h : Rates} {eps : ℕ} {o a b : Ray} (hc : ok (coneEx h eps o a b).slice.expand = true) :
    cone h eps o a b := by
  intro s t u hs ht hu
  have key := slice_nonneg (p := coneEx h eps o a b) (by rfl) hc hs ht hu
  simp only [coneEx, polyEx_denote, lin, denote_add, denote_mul, denote_n, denote_s, denote_t, denote_u] at key
  exact key

/-- The integrand of `road`, term by term. -/
def roadEx (h : Rates) (o : Origin) (v : FitData) (a b c d : ℤ) : Ex :=
  let N := .s+.t+.u
  let A := Ex.c a*.t + Ex.c c*.u
  let B := Ex.c b*.t + Ex.c d*.u
  let x := n o.a*N + A
  let y := n o.b*N + B
  let z := Ex.c scale*N
  n 2*x*y*z*polyEx h (n 0) x y z * (Ex.c scale*sq z) +
    gainEx h x y z * (Ex.c v.base*sq z + A*(Ex.c v.X*z + Ex.c v.XX*A + Ex.c v.XY*B) +
      B*(Ex.c v.Y*z + Ex.c v.YY*B))

theorem road_of {h : Rates} {o : Origin} {v : FitData} {a b c d : ℤ}
    (hc : ok (roadEx h o v a b c d).slice.expand = true) : road h o v a b c d := by
  intro s t u hs ht hu
  have key := slice_nonneg (p := roadEx h o v a b c d) (by rfl) hc hs ht hu
  simp only [roadEx, polyEx_denote, gainEx_denote, denote_add, denote_mul, denote_sq, denote_n, denote_c,
    denote_s, denote_t, denote_u, Nat.cast_ofNat, Nat.cast_zero] at key
  simp only [FitData.form]
  exact key

end Boost.Chord.Mirror.Expand
