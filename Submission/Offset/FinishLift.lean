/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.Isolate
import Submission.Boost.Lift

noncomputable section
open scoped Classical
namespace Boost.Offset.Finish
open Boost.Lift

variable {I : Type} {e : I → Val} {p κ b k R : ℕ} [Fact p.Prime]
  {s t : ℕ → ℕ} {P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop} {u : I → Input κ}

omit [Fact p.Prime] in
theorem regular (hb : 0 < b) (hp : 4*2^b < p) (v : Input κ) (x y z q : ℕ) :
    Regular (trial b v x y z q) p (2^b) :=
  ⟨bounded v x y z q hb, tags v x y z q b, modes v x y z q hb hp, sound hb v x y z q,
    fun a _ => target_bound hb v q a,
    fun _ _ _ _ h => congrArg (mode (2^b)) h, fun _ _ _ _ h => congrArg (mode (2^b)) h,
    fun _ _ _ _ h => congrArg (mode (2^b)) h⟩

structure Safe (p κ b k R : ℕ) (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) (s t : ℕ → ℕ) : Prop where
  pred : ∀ n, P n (dim κ b n) (k*s n) (s n) (t n)
  pos : ∀ n, 0 < t n
  cost : ∀ n, n ≤ t n
  shrink : ∀ n, ∃ a, n * 8^(k*s n) * a ≤ p^(k*s n) ∧ n^3 < a^R

def cost (κ b : ℕ) (t : ℕ → ℕ) (n : ℕ) := 2^dim κ b n * t n

theorem run_carries (hb : 0 < b) (hp : 4*2^b < p)
    (h : IsolatedOK p (2^b) P) (hs : Short id s)
    (fs : FastN (Input.n (κ := κ)) Input.env (s ∘ Input.n))
    (safe : Safe p κ b k R P s t)
    (fu : access u e) {x y z : ∀ i, Fin (colors (u i).n)}
    (fx : FastN (size u) e (fun i => (x i).val)) (fy : FastN (size u) e (fun i => (y i).val))
    (fz : FastN (size u) e (fun i => (z i).val)) :
    Can (size u) e (cost κ b t ∘ size u) (fun i => flag (∃ q : Fin (2^width κ b (u i).n),
      (trial b (u i) (x i).val (y i).val (z i).val q.val).yes)) := by
  let n := size u
  let len := fun i => 2^width κ b (n i)
  have pl : Poly n len := (width_short κ b n).pow 2
  have fl : FastN n e len := (FastN.const 2).pow (width_fast κ b) (width_short κ b n).slow
  have hc : ∀ i, 0 < t (n i) := fun i => safe.pos (n i)
  have hle (i : I) : len i * t (n i) ≤ cost κ b t (n i) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  refine Can.le ?_ hle
  apply any_bound pl fl hc
  let v := fun j : Idx len => u j.1
  have fv : access v (ext e len) := Fast.extend fu len
  have hs' : Short (size v) (s ∘ size v) := hs.comp (size v)
  have fs' : FastN (size v) (ext e len) (s ∘ size v) := Fast.comp fv (fs.pull v)
  have sc := (colors_short n).comp (Sigma.fst : Idx len → I)
  exact isolate h R (by omega) (t := t ∘ size v) (fun j : Idx len => trial b (v j) (x j.1).val (y j.1).val (z j.1).val j.2.val)
    (ready hb fv (Fast.extend fx len) (sc.mono fun j => (x j.1).isLt.le)
      (Fast.extend fy len) (sc.mono fun j => (y j.1).isLt.le)
      (Fast.extend fz len) (sc.mono fun j => (z j.1).isLt.le)
      (FastN.idx (n := n) (e := e) (len := len)) pl.index)
    (hs'.mul k) ((FastN.const k).mul fs') hs' fs' (fun _ => safe.pred _)
    (fun _ => regular hb hp _ _ _ _ _) (fun _ => safe.cost _) (fun _ => safe.shrink _)

theorem lift_ok (κ b : ℕ) (s t : ℕ → ℕ)
    (hb : 0 < b) (hp : 4*2^b < p) (h : IsolatedOK p (2^b) P) (hs : Short id s)
    (fs : FastN (Input.n (κ := κ)) Input.env (s ∘ Input.n))
    (safe : Safe p κ b k R P s t) :
    Can (Input.n (κ := κ)) Input.env (fun i => 2^(Lift.dim κ b i.n) * t i.n) Input.out := by
  let n := Input.n (κ := κ)
  let len := fun i => colors (n i)
  let cost := cost κ b t ∘ n
  let env := Input.env (κ := κ)
  have hc : ∀ i, 0 < cost i := fun i => Nat.mul_pos (Nat.pow_pos (by decide)) (safe.pos (n i))
  have sl : Slow n len := (colors_short n).slow
  have fl : FastN n env len := colors_fast
  suffices hh : Can n env cost (fun u => flag (∃ x y z : Fin (len u), ∃ q : Fin (2^width κ b u.n),
      (trial b u x.val y.val z.val q.val).yes)) by
    apply hh.congr
    intro i
    change flag _ = flag i.yes
    exact congrArg flag (propext (input_iff i hb).symm)
  apply any_slow sl fl hc
  let len₁ := len ∘ (Sigma.fst : Idx len → Input κ)
  let len₂ := len₁ ∘ (Sigma.fst : Idx len₁ → Idx len)
  apply any_slow (sl.comp Sigma.fst) (Fast.extend fl len) (fun z => hc z.1)
  apply any_slow ((sl.comp Sigma.fst).comp Sigma.fst) (Fast.extend (Fast.extend fl len) len₁)
    (fun z => hc z.1.1)
  let u := fun z : Idx len₂ => z.1.1.1
  have fu : access u (ext (ext (ext env len) len₁) len₂) :=
    Fast.extend (Fast.extend (Fast.extend (Can.id (n := n) (e := env)) len) len₁) len₂
  exact run_carries hb hp h hs fs safe fu (x := fun z => z.1.1.2) (y := fun z => z.1.2)
    (z := fun z => z.2)
    (Fast.extend (Fast.extend (FastN.idx (n := n) (e := env) (len := len)) len₁) len₂)
    (Fast.extend (FastN.idx (n := n ∘ Sigma.fst) (e := ext env len) (len := len₁)) len₂)
    (FastN.idx (n := n ∘ Sigma.fst ∘ Sigma.fst) (e := ext (ext env len) len₁) (len := len₂))

end Boost.Offset.Finish
