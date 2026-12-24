/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.Linear
import Submission.Boost.Hash

noncomputable section
open scoped Classical
open Finset
namespace Boost.Joint
namespace BasisSearch

variable {p : ℕ} [Fact p.Prime]

section Algebra

variable {d j : ℕ} (G : Rows p j d)

theorem vec_card (p d : ℕ) [Fact p.Prime] : Fintype.card (Vec p d) = p ^ d := by
  simp only [Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card]

theorem push_add (x y : Vec p d) : push G (x + y) = push G x + push G y := by
  funext i
  simp only [push, Pi.add_apply, mul_add, sum_add_distrib]

theorem push_sub (x y : Vec p d) : push G (x - y) = push G x - push G y := by
  funext i
  simp only [push, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem push_smul (a : ZMod p) (x : Vec p d) : push G (a • x) = a • push G x := by
  funext i
  simp only [push, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm a]

def mass (y : Vec p j) : ℕ := ∑ x, if push G x = y then 1 else 0

theorem mass_le (y : Vec p j) : mass G y ≤ p^d := by
  exact (sum_le_sum (s := univ) (g := fun _ => 1) (f := fun x => if push G x = y then 1 else 0)
    (fun _ _ => by split <;> simp)).trans (by simp)

theorem mass_shift (x : Vec p d) : mass G (push G x) = mass G 0 := by
  unfold mass
  rw [← Equiv.sum_comp (Equiv.addRight x) (fun y => if push G y = push G x then 1 else 0)]
  simp only [Equiv.coe_addRight, push_add, add_eq_right]

theorem mass_eq_iff (y : Vec p j) : mass G y = mass G 0 ↔ ∃ x, push G x = y := by
  refine ⟨fun he => ?_, fun ⟨x,hx⟩ => hx ▸ mass_shift G x⟩
  have hp : 0 < mass G 0 := by
    unfold mass
    rw [sum_boole, Nat.cast_id, card_pos]
    exact ⟨0, mem_filter.mpr ⟨mem_univ _, by funext i; simp [push]⟩⟩
  rw [← he, mass, sum_boole, Nat.cast_id, card_pos] at hp
  obtain ⟨x,hx⟩ := hp
  exact ⟨x,(mem_filter.mp hx).2⟩

theorem free_iff : Free G ↔ p^d = p^j * mass G 0 := by
  have upper (y : Vec p j) (_ : y ∈ univ) : mass G y ≤ mass G 0 := by
    by_cases hy : ∃ x, push G x = y
    · exact ((mass_eq_iff G y).mpr hy).le
    · push Not at hy
      simp [mass,hy]
  have total : (∑ y, mass G y) = p^d := by
    unfold mass
    rw [sum_comm]
    simp
  have target : (∑ _ : Vec p j, mass G 0) = p^j * mass G 0 := by
    rw [sum_const, card_univ, vec_card, smul_eq_mul]
  rw [← total, ← target, sum_eq_sum_iff_of_le upper]
  simp only [mass_eq_iff, mem_univ, forall_const]
  rfl

def unit (p : ℕ) (k : Fin (d+1)) : Vec p d := fun t => if t.val = k.val then 1 else 0

def good (k : Fin (d+1)) : Prop := Free (step G (unit p k))

theorem exists_good (hG : Free G) (h : j < d) : ∃ k, good G k := by
  have hn : ¬ Function.Injective (push G) := by
    intro hi
    have hcard := Fintype.card_le_of_injective (push G) hi
    rw [vec_card, vec_card] at hcard
    exact (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt h).not_ge hcard
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨v,w,hvw,hne⟩ := hn
  have hex : ∃ k, v k ≠ w k := by simpa [funext_iff] using hne
  obtain ⟨k,hk⟩ := hex
  let u := v - w
  have hu : u k ≠ 0 := sub_ne_zero.mpr hk
  have hu0 : push G u = 0 := by rw [show u = v - w from rfl, push_sub, hvw, sub_self]
  refine ⟨k.castSucc, ?_⟩
  intro y
  obtain ⟨x,hx⟩ := hG (fun i => y i.castSucc)
  let a := (y (Fin.last j) - x k) / u k
  refine ⟨x + a • u, ?_⟩
  funext i
  refine Fin.lastCases ?_ (fun r => ?_) i
  · have he : (x + a • u) k = y (Fin.last j) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, div_mul_cancel₀ _ hu]
      abel
    simpa [push, step, unit, ← Fin.ext_iff] using he
  · have he : push G (x + a • u) = fun i => y i.castSucc := by
      rw [push_add, push_smul, hu0, smul_zero, add_zero, hx]
    simpa only [push, step, Fin.snoc_castSucc] using congrFun he r

def advance : Rows p (j+1) d :=
  step G (unit p (Search.select (Nat.succ_pos d) (good G)))

def extend : (k : ℕ) → Rows p (j+k) d
  | 0 => G
  | k+1 => advance (extend k)

theorem extend_free (hG : Free G) (k : ℕ) (h : j + k ≤ d) : Free (extend G k) := by
  induction k with
  | zero => exact hG
  | succ k ih =>
    exact Search.select_spec (Nat.succ_pos d) (f := good (extend G k))
      (exists_good _ (ih (by omega)) (by omega))

theorem extend_first (k : ℕ) (i : Fin j) : extend G k (i.castAdd k) = G i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Fin.castSucc_castAdd, extend, advance, step, Fin.snoc_castSucc, ih]

def full := extend G (d-j)

def tail (x : Vec p d) : Vec p (d-j) := fun t => push (full G) x (Fin.natAdd j t)

theorem full_push (x : Vec p d) : push (full G) x = Fin.append (push G x) (tail G x) := by
  funext i
  refine Fin.addCases (fun t => ?_) (fun t => ?_) i
  · rw [Fin.append_left]
    simp only [push, full, extend_first]
  · rw [Fin.append_right]; rfl

theorem full_bij (hG : Free G) (h : j ≤ d) : Function.Bijective (push (full G)) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  exact ⟨extend_free G hG _ (by omega), by rw [vec_card,vec_card,Nat.add_sub_of_le h]⟩

def equiv (hG : Free G) (h : j ≤ d) := Equiv.ofBijective _ (full_bij G hG h)

def complete (hG : Free G) (h : j ≤ d) : Completion G where
  tail := tail G
  back a b := (equiv G hG h).symm (Fin.append a b)
  add x y := by funext t; simp only [tail, push_add, Pi.add_apply]
  inv x := by rw [← full_push]; exact (equiv G hG h).symm_apply_apply x
  right a b := by
    let x := (equiv G hG h).symm (Fin.append a b)
    have he : push (full G) x = Fin.append a b := (equiv G hG h).apply_symm_apply _
    rw [full_push] at he
    constructor
    · funext i; simpa only [Fin.append_left] using congrFun he (i.castAdd (d-j))
    · funext i; simpa only [Fin.append_right] using congrFun he (Fin.natAdd j i)

end Algebra

variable {I : Type} {n j d : I → ℕ} {e : I → Val}
  {G : ∀ i, Rows p (j i) (d i)}

theorem push_fast (sd : Short n d) (fd : FastN n e d) (hg : MatrixOK n d e j G)
    (x : ∀ i, Vec p (d i)) (fx : FastV n e x) :
    FastV n e (fun i => push (G i) (x i)) := by
  let proj := (Sigma.fst : Idx j → I)
  have he : Fast (n ∘ proj) (ext e j) (e ∘ proj) := Can.fst _ _
  have hr := (hg.pull proj he).row (fun r => r.2) FastN.idx
  have hx : FastV (n ∘ proj) (ext e j) (fun r => x (proj r)) := Fast.extend fx j
  apply FastV.tab hg.len hg.short.slow
  exact FastF.finSum (d := d ∘ proj) (fun r k => G r.1 r.2 k * x r.1 k)
    (sd.slow.comp proj) (Fast.extend fd j)
    ((FastV.atIdx (sd.poly.comp proj) hr).zip (FastV.atIdx (sd.poly.comp proj) hx) (· * ·))

abbrev width (p : ℕ) [Fact p.Prime] (d : ℕ) := Fintype.card (ZMod p) ^ d

theorem mass_can (sd : Short n d) (fd : FastN n e d) (hg : MatrixOK n d e j G) :
    Can n e (fun i => p ^ d i) (fun i => .nat (mass (G i) 0)) := by
  let len (i : I) := width p (d i)
  let proj := (Sigma.fst : Idx len → I)
  let x (r : Idx len) : Vec p (d r.1) := Radix.all (d r.1) r.2
  have he : Fast (n ∘ proj) (ext e len) (e ∘ proj) := Can.fst _ _
  have fx : FastV (n ∘ proj) (ext e len) x :=
    Radix.all_fast (sd.comp proj) (Fast.extend fd len) (k := fun r => r.2) FastN.idx
  have hg' := hg.pull proj he
  have hpush := push_fast (sd.comp proj) (Fast.extend fd len) hg' x fx
  have htest := FastV.eq hg'.short hg'.len hpush (FastV.const hg'.short hg'.len 0)
  have pl : Poly n len := sd.pow _
  have fl : FastN n e len := FastN.pow (.const _) fd sd.slow
  let w (i : I) (z : Vec p (d i)) : ℤ := if push (G i) z = 0 then 1 else 0
  have hw : FastZ (n ∘ proj) (ext e len) (fun r => w r.1 (x r)) := by
    apply htest.congr
    intro r
    simp only [w,proj,Pi.zero_def]
    split_ifs <;> first | rfl | contradiction
  have hc := Can.sum pl fl (fun i k => w i (Radix.all (d i) k)) hw
  apply (hc.le (s := fun i => p ^ d i) (fun i => by simp [len,width])).congr
  intro i
  rw [Equiv.sum_comp (Radix.all (d i)) (w i)]
  simp only [Val.nat,mass,w,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem free_can (sd : Short n d) (fd : FastN n e d) (hg : MatrixOK n d e j G) :
    Can n e (fun i => p ^ d i) (fun i => Search.bit (Free (G i))) := by
  let env (i : I) := Val.pair (e i) (.nat (mass (G i) 0))
  have he : Fast n env e := Can.fst _ _
  have hm : FastN n env (fun i => mass (G i) 0) := Can.snd _ _
  have pm : Poly n (fun i => mass (G i) 0) := (sd.pow p).mono fun _ => mass_le ..
  have fh := FastN.pow (.const p) (Fast.comp he fd) sd.slow
  have fj := FastN.pow (.const p) (Fast.comp he hg.len) hg.short.slow
  have test := FastN.eq fh (fj.mul hm) (sd.pow p) ((hg.short.pow p).mul pm)
  apply Search.post (Tensor.keep (mass_can sd fd hg))
  apply test.congr
  intro i
  simp only [Search.bit,free_iff]
  split_ifs <;> rfl

theorem unit_fast (p : ℕ) [Fact p.Prime] (sd : Short n d) (fd : FastN n e d)
    (k : ∀ i, Fin (d i+1)) (fk : FastN n e (fun i => (k i).val)) :
    FastV n e (fun i => unit p (k i)) := by
  have pk : Poly n (fun i => (k i).val) := sd.poly.mono fun i => Nat.le_of_lt_succ (k i).isLt
  have test := FastN.eq (e := ext e d) FastN.idx (Fast.extend fk d) sd.poly.index
    (pk.comp Sigma.fst)
  apply FastV.tab fd sd.slow
  apply (test.ite (FastF.const (1 : ZMod p)) (FastF.const (0 : ZMod p))).congr
  intro r
  simp only [unit]
  split_ifs <;> rfl

theorem advance_can (sd : Short n d) (fd : FastN n e d) (hg : MatrixOK n d e j G) :
    Can n e (fun i => p ^ d i) (fun i => matrix (advance (G i))) := by
  let len (i : I) := d i + 1
  let cost (i : I) := p ^ d i
  let idx (i : I) := Search.select (Nat.succ_pos (d i)) (good (G i))
  have hidx : Can n e cost (fun i => .nat (idx i).val) := by
    apply Search.select_can (fun i => good (G i)) (fun i => Nat.succ_pos (d i))
      (fd.add (.const 1)) (sd.slow.add (.const 1)) (fun i => Nat.pow_pos (Fact.out : p.Prime).pos)
    let proj := (Sigma.fst : Idx len → I)
    have he : Fast (n ∘ proj) (ext e len) (e ∘ proj) := Can.fst _ _
    have hg' := hg.pull proj he
    have hr := unit_fast p (sd.comp proj) (Fast.extend fd len) (fun r => r.2) FastN.idx
    have hstep := Search.append_row (fun r => G (proj r)) (fun r => unit p r.2) hg' hr
    exact free_can (sd.comp proj) (Fast.extend fd len) hstep
  let env (i : I) := Val.pair (e i) (.nat (idx i).val)
  have he : Fast n env e := Can.fst _ _
  have hr := unit_fast p sd (Fast.comp he fd) idx (Can.snd _ _)
  exact Search.post (Tensor.keep hidx) (Search.append_row G _ (hg.pull id he) hr).fast

theorem full_can (sd : Short n d) (fd : FastN n e d) (hg : MatrixOK n d e j G) :
    Can n e (fun i => p ^ d i) (fun i => matrix (full (G i))) := by
  let len (i : I) := d i - j i
  have sl : Short n len := sd.mono fun _ => Nat.sub_le ..
  have fl : FastN n e len := fd.sub hg.len sd.poly hg.short.poly
  let state (i : I) (k : ℕ) := matrix (extend (G i) k)
  let env (r : Idx len) := Val.pair (ext e len r) (state r.1 r.2.val)
  let proj := (Sigma.fst : Idx len → I)
  let rows (r : Idx len) := extend (G (proj r)) r.2.val
  let count (r : Idx len) := j (proj r) + r.2.val
  have he : Fast (n ∘ proj) env (ext e len) := Can.fst _ _
  have hold : MatrixOK (n ∘ proj) (d ∘ proj) env count rows :=
    ⟨(hg.short.comp proj).add sl.index,
      FastN.add (Tensor.pullFast proj (Fast.fst he) hg.len) (Fast.snd he),Can.snd _ _⟩
  have body := advance_can (sd.comp proj) (Tensor.pullFast proj (Fast.fst he) fd) hold
  exact (Can.iterBound (b := fun i => p ^ d i) sl.poly fl state hg.fast
    (fun _ => Nat.pow_pos (Fact.out : p.Prime).pos) body).mono (Within.mul sl.slow)

def table {d j : ℕ} (M : Rows p j d) :=
  Val.hist (fun k => Radix.code (push M (Radix.all d k))) (fun k => k.val)

theorem table_can (sd : Short n d) (fd : FastN n e d) (hg : MatrixOK n d e j G) :
    Can n e (fun i => p ^ d i) (fun i => table (G i)) := by
  let len (i : I) := width p (d i)
  let proj := (Sigma.fst : Idx len → I)
  let x (r : Idx len) : Vec p (d r.1) := Radix.all (d r.1) r.2
  have he : Fast (n ∘ proj) (ext e len) (e ∘ proj) := Can.fst _ _
  have fx : FastV (n ∘ proj) (ext e len) x :=
    Radix.all_fast (sd.comp proj) (Fast.extend fd len) (k := fun r => r.2) FastN.idx
  have hg' := hg.pull proj he
  have hpush := push_fast (sd.comp proj) (Fast.extend fd len) hg' x fx
  have fk := Radix.code_fast hg'.short hg'.len hpush
  have pk := Radix.code_poly hg'.short (fun r => push (G (proj r)) (x r))
  have pl : Poly n len := sd.pow _
  have fl : FastN n e len := FastN.pow (.const _) fd sd.slow
  exact (Can.histFast pl fl (fun i k => Radix.code (push (G i) (Radix.all (d i) k)))
    (fun _ k => k.val) pk (Fast.pair fk FastN.idx)).le fun i => by simp [len,width]

theorem table_get (sd : Short n d) (fd : FastN n e d) (sj : Short n j) (fj : FastN n e j)
    (hi : ∀ i, Function.Injective (push (G i))) (ht : Fast n e (fun i => table (G i)))
    (x : ∀ i, Vec p (d i)) (fx : FastV n e (fun i => push (G i) (x i))) : FastV n e x := by
  let idx (i : I) := (Radix.all (d i)).symm (x i)
  have fr : FastN n e (fun i => (idx i).val) := by
    unfold table Val.hist at ht
    apply (Fast.read ht (Radix.code_fast sj fj fx)
      (Radix.code_poly sj (fun i => push (G i) (x i)))).congr
    intro i
    congr 1
    rw [sum_eq_single (idx i)]
    · simp [idx]
    · intro k _ hk
      exact if_neg fun heq => hk ((Equiv.eq_symm_apply (Radix.all _)).mpr
        (hi i (Radix.code_injective heq)))
    · simp
  apply (Radix.all_fast sd fd (k := idx) fr).congr
  intro i
  simp [idx]

theorem append_fast {b : I → ℕ} (sj : Short n j) (fj : FastN n e j)
    (sb : Short n b) (fb : FastN n e b)
    (x : ∀ i, Vec p (j i)) (y : ∀ i, Vec p (b i)) (fx : FastV n e x) (fy : FastV n e y) :
    FastV n e (fun i => Fin.append (x i) (y i)) := by
  let len (i : I) := j i + b i
  have sl : Short n len := sj.add sb
  have test : FastP (n ∘ Sigma.fst) (ext e len) (fun r => r.2.val < j r.1) :=
    FastN.lt FastN.idx (Fast.extend fj len) sl.poly.index (sj.poly.comp Sigma.fst)
  apply FastV.tab (fj.add fb) sl.slow
  apply Can.cond test
  · let A := {r : Idx len // r.2.val < j r.1}
    let u (r : A) := r.val.1
    let k (r : A) : Fin (j (u r)) := ⟨r.val.2.val,r.property⟩
    have hx : FastV (n ∘ u) (ext e len ∘ Subtype.val) (fun r => x (u r)) :=
      Fast.pull (Fast.extend fx len) Subtype.val
    apply (FastV.get hx k (Can.snd _ _) (sj.poly.comp u)).congr
    intro r
    exact congrArg item (Fin.append_left (x (u r)) (y (u r)) (k r)).symm
  · let A := {r : Idx len // ¬r.2.val < j r.1}
    let u (r : A) := r.val.1
    let k (r : A) : Fin (b (u r)) := ⟨r.val.2.val - j (u r), by
      have h : r.val.2.val < j (u r) + b (u r) := r.val.2.isLt
      have h' : ¬ r.val.2.val < j (u r) := r.property
      omega⟩
    have hy : FastV (n ∘ u) (ext e len ∘ Subtype.val) (fun r => y (u r)) :=
      Fast.pull (Fast.extend fy len) Subtype.val
    have fk : FastN (n ∘ u) (ext e len ∘ Subtype.val) (fun r => (k r).val) :=
      FastN.sub (Can.snd _ _) (Tensor.pullFast u (Can.fst _ _) fj)
        (sl.poly.index.comp Subtype.val) (sj.poly.comp u)
    apply (FastV.get hy k fk (sb.poly.comp u)).congr
    intro r
    have heq : Fin.natAdd (j (u r)) (k r) = r.val.2 :=
      Fin.ext (Nat.add_sub_of_le (le_of_not_gt r.property))
    exact congrArg item ((Fin.append_right (x (u r)) (y (u r)) (k r)).symm.trans
      (congrArg (Fin.append (x (u r)) (y (u r))) heq))

theorem tail_fast (sd : Short n d) (fd : FastN n e d) (sj : Short n j) (fj : FastN n e j)
    (hm : MatrixOK n d e (fun i => j i + (d i-j i)) (fun i => full (G i)))
    (x : ∀ i, Vec p (d i)) (fx : FastV n e x) : FastV n e (fun i => tail (G i) (x i)) := by
  let len (i : I) := d i - j i
  have sl : Short n len := sd.mono fun _ => Nat.sub_le ..
  have fl : FastN n e len := fd.sub fj sd.poly sj.poly
  have fpush := push_fast sd fd hm x fx
  have ft : FastV (n ∘ Sigma.fst) (ext e len) (fun r => push (full (G r.1)) (x r.1)) :=
    Fast.extend fpush len
  apply FastV.tab fl sl.slow
  exact FastV.get ft (fun r => Fin.natAdd (j r.1) r.2)
    (FastN.add (Fast.extend fj len) FastN.idx) (hm.short.poly.comp Sigma.fst)

theorem back_fast (sd : Short n d) (fd : FastN n e d) (sj : Short n j) (fj : FastN n e j)
    (hG : ∀ i, Free (G i)) (hj : ∀ i, j i ≤ d i)
    (ht : Fast n e (fun i => table (full (G i))))
    (a : ∀ i, Vec p (j i)) (b : ∀ i, Vec p (d i-j i)) (fa : FastV n e a) (fb : FastV n e b) :
    FastV n e (fun i => (complete (G i) (hG i) (hj i)).back (a i) (b i)) := by
  let len (i : I) := d i - j i
  have sl : Short n len := sd.mono fun _ => Nat.sub_le ..
  have fl : FastN n e len := fd.sub fj sd.poly sj.poly
  apply table_get (G := fun i => full (G i)) sd fd (sj.add sl) (fj.add fl)
    (fun i => (full_bij _ (hG i) (hj i)).injective) ht
  apply (append_fast sj fj sl fl a b fa fb).congr
  intro i
  exact congrArg vec ((equiv (G i) (hG i) (hj i)).apply_symm_apply (Fin.append (a i) (b i))).symm

end BasisSearch

open BasisSearch in
theorem linear_goal : LinearGoal := by
  intro p hp I n d j e G sd fd hg
  refine ⟨push_fast sd fd hg,free_can sd fd hg,?_⟩
  intro hG hj
  let aux (i : I) := Val.pair (e i) (matrix (full (G i)))
  let env (i : I) := Val.pair (aux i) (table (full (G i)))
  have he : Fast n aux e := Can.fst _ _
  have sl : Short n (fun i => d i - j i) := sd.mono fun _ => Nat.sub_le ..
  have fl := fd.sub hg.len sd.poly hg.short.poly
  have hm : MatrixOK n d aux (fun i => j i + (d i-j i)) (fun i => full (G i)) :=
    ⟨hg.short.add sl, Fast.comp he (hg.len.add fl), Can.snd _ _⟩
  have hc : Can n e (fun i => p^d i) env := Tensor.serial (Tensor.keep (full_can sd fd hg))
    (Tensor.keep (table_can sd (Fast.comp he fd) hm))
  refine ⟨fun i => complete (G i) (hG i) (hj i),env,hc,?_⟩
  intro J u r hr
  have ha : Fast (n ∘ u) r (aux ∘ u) := Fast.fst hr
  have he' : Fast (n ∘ u) r (e ∘ u) := Fast.fst ha
  have fd' : FastN (n ∘ u) r (d ∘ u) := Tensor.pullFast u he' fd
  have fj' : FastN (n ∘ u) r (j ∘ u) := Tensor.pullFast u he' hg.len
  exact ⟨tail_fast (G := fun z => G (u z)) (sd.comp u) fd' (hg.short.comp u) fj' (hm.pull u ha),
    back_fast (G := fun z => G (u z)) (sd.comp u) fd' (hg.short.comp u) fj'
      (fun z => hG (u z)) (fun z => hj (u z)) (Fast.snd hr)⟩

end Boost.Joint

#print axioms Boost.Joint.linear_goal
