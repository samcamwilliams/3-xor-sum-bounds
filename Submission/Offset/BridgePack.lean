/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.BridgeDict

noncomputable section
open scoped Classical
namespace Boost.Offset.Bridge

abbrev Block (p h : ℕ) := Fin h → ZMod p
abbrev Head (p a b : ℕ) := Block p a × Block p b

variable {p a b c w : ℕ}

section
variable {s j : ℕ}

def pack (x : Block p (w*s)) : Wrd (Block p w) s :=
  fun i k => x (finProdFinEquiv (k,i))

theorem pack_inj : Function.Injective (pack (p := p) (w := w) (s := s)) := by
  intro x y h
  funext i
  obtain ⟨⟨k,t⟩,rfl⟩ := (finProdFinEquiv (m := w) (n := s)).surjective i
  exact congrFun (congrFun h t) k

def front (x : Block p ((a+b)*s)) : Wrd (Head p a b) s :=
  fun i => (pack (pref x) i,pack (suff x) i)

theorem front_inj : Function.Injective (front (p := p) (a := a) (b := b) (s := s)) := by
  intro x y h
  exact hash_eq_iff.mpr ⟨pack_inj (funext fun i => congrArg Prod.fst (congrFun h i)),
    pack_inj (funext fun i => congrArg Prod.snd (congrFun h i))⟩

def pad (c s : ℕ) (x : Block p j) : Block p (c*s) :=
  fun i => if h : i.val < j then x ⟨i.val,h⟩ else 0

def paint (c s : ℕ) (x : Block p j) : Wrd (Block p c) s := pack (pad c s x)

theorem paint_add (c s : ℕ) (x y : Block p j) : paint c s (x+y) = paint c s x + paint c s y := by
  funext t i
  simp only [paint,pack,pad,Pi.add_apply]
  split <;> simp

theorem paint_inj (h : j ≤ c*s) : Function.Injective (paint (p := p) (j := j) c s) := by
  intro x y he
  have hh : pad c s x = pad c s y := pack_inj he
  funext i
  simpa [pad,i.isLt] using congrFun hh (i.castLE h)

variable [NeZero p]

def addr (x : Wrd (Head p a b) s) (z : Wrd (Block p w) s) :=
  Radix.code (fun i => (x i,z i))

theorem addr_eq {x x' : Wrd (Head p a b) s} {z z' : Wrd (Block p w) s} :
    addr x z = addr x' z' ↔ x = x' ∧ z = z' := by
  unfold addr
  rw [Radix.code_injective.eq_iff]
  exact ⟨fun h => ⟨funext fun i => congrArg Prod.fst (congrFun h i),
    funext fun i => congrArg Prod.snd (congrFun h i)⟩,fun ⟨h,k⟩ => by rw [h,k]⟩

def key (v : Block p ((a+b+w)*s)) := addr (front (pref v)) (pack (suff v))

theorem key_inj : Function.Injective (key (p := p) (a := a) (b := b) (w := w) (s := s)) := by
  intro x y h
  obtain ⟨hl,hr⟩ := addr_eq.mp h
  exact hash_eq_iff.mpr ⟨front_inj hl,pack_inj hr⟩
end

variable {I : Type} {n s j : I → ℕ} {e : I → Val}

theorem fast_block [NeZero p] (x : I → Block p w)
    (f : ∀ k, FastF n e (fun i => x i k)) : FastF n e x := by
  induction w with
  | zero =>
    apply (FastF.const (0 : Block p 0)).congr
    intro i
    exact congrArg item (funext fun k => Fin.elim0 k)
  | succ w ih =>
    have tail := ih (fun i k => x i k.succ) (fun k => f k.succ)
    apply ((f 0).zip tail (fun z y => (Fin.cons z y : Block p (w+1)))).congr
    intro i
    apply congrArg item
    funext k
    cases k using Fin.cases <;> simp

variable [NeZero p]

theorem fast_pack (hs : Short n s) (fs : FastN n e s) {x : ∀ i, Block p (w*s i)}
    (hx : FastV n e x) : FastV n e (fun i => pack (x i)) := by
  apply FastV.tab fs hs.slow
  apply fast_block
  intro k
  have hv : FastV (n ∘ Sigma.fst) (ext e s) (s := (fun i => w*s i) ∘ Sigma.fst)
      (fun z => x z.1) := Fast.extend hx s
  exact hv.get (fun z => finProdFinEquiv (k,z.2))
    (FastN.idx.add (FastN.mul (Fast.extend fs s) (.const k.val))) ((hs.mul w).poly.comp Sigma.fst)

theorem fast_split (hs : Short n s) (fs : FastN n e s) {x : ∀ i, Block p ((a+b)*s i)}
    (hx : FastV n e x) : FastV n e (fun i => pref (x i)) ∧ FastV n e (fun i => suff (x i)) := by
  have get (m : ℕ) (r : ∀ i, Fin (m*s i) → Fin ((a+b)*s i))
      (fr : FastN (n ∘ Sigma.fst) (ext e (fun i => m*s i)) (fun z => (r z.1 z.2).val)) :
      FastV n e (fun i k => x i (r i k)) := by
    let len := fun i => m*s i
    have hv : FastV (n ∘ Sigma.fst) (ext e len) (s := (fun i => (a+b)*s i) ∘ Sigma.fst)
        (fun z => x z.1) := Fast.extend hx len
    exact FastV.tab ((FastN.const m).mul fs) (hs.mul m).slow _
      (hv.get (fun z => r z.1 z.2) fr ((hs.mul _).poly.comp Sigma.fst))
  exact ⟨get a (fun i k => (Fin.castAdd (b*s i) k).cast (Nat.add_mul a b (s i)).symm) FastN.idx,
    get b (fun i k => (Fin.natAdd (a*s i) k).cast (Nat.add_mul a b (s i)).symm)
      (FastN.add (Fast.extend ((FastN.const a).mul fs) _) FastN.idx)⟩

theorem fast_front (hs : Short n s) (fs : FastN n e s) {x : ∀ i, Block p ((a+b)*s i)}
    (hx : FastV n e x) : FastV n e (fun i => front (x i)) := by
  obtain ⟨hl,hr⟩ := fast_split hs fs hx
  exact FastV.zip hs fs (fast_pack hs fs hl) (fast_pack hs fs hr) Prod.mk

theorem fast_paint (c : ℕ) (hs : Short n s) (fs : FastN n e s) (hj : Short n j) (fj : FastN n e j)
    {x : ∀ i, Block p (j i)} (hx : FastV n e x) : FastV n e (fun i => paint c (s i) (x i)) := by
  let len := fun i => c*s i
  apply fast_pack hs fs (x := fun i => pad c (s i) (x i))
  apply FastV.tab ((FastN.const c).mul fs) (hs.mul c).slow
  have test : FastP (n ∘ Sigma.fst) (ext e len) (fun z => z.2.val < j z.1) :=
    FastN.lt FastN.idx (Fast.extend fj len) (hs.mul c).poly.index (hj.poly.comp Sigma.fst)
  apply Can.cond test
  · let J := {z : Idx len // z.2.val < j z.1}
    let u : J → I := fun z => z.val.1
    have h : FastV (n ∘ u) (fun z => ext e len z.val) (s := j ∘ u) (fun z => x (u z)) :=
      Tensor.pullFast u (Can.fst _ _) hx
    apply (h.get (fun z => ⟨z.val.2.val,z.property⟩) (Can.snd _ _) (hj.poly.comp u)).congr
    intro z
    simp only [pad,dif_pos z.property,u]
  · apply (FastF.const (0 : ZMod p)).congr
    intro z
    simp only [pad,dif_neg z.property]

theorem fast_addr (hs : Short n s) (fs : FastN n e s) {x : ∀ i, Wrd (Head p a b) (s i)}
    {z : ∀ i, Wrd (Block p w) (s i)} (hx : FastV n e x) (hz : FastV n e z) :
    FastN n e (fun i => addr (x i) (z i)) :=
  Radix.code_fast hs fs (FastV.zip hs fs hx hz Prod.mk)

theorem poly_addr (hs : Short n s) (x : ∀ i, Wrd (Head p a b) (s i)) (z : ∀ i, Wrd (Block p w) (s i)) :
    Poly n (fun i => addr (x i) (z i)) :=
  Radix.code_poly hs (fun i k => (x i k,z i k))

end Boost.Offset.Bridge
