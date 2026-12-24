/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Mid.Defs

noncomputable section
open scoped Classical
open Fintype (card)
open Finset
namespace Boost.Mid
open Joint Offset Tensor

namespace FrameBuild

variable {G A I : Type} [Fintype G] [AddCommGroup G] [Fintype A] {a b s d : ℕ}

def decode (hc : card A = d) (s : ℕ) : Fin (d^s) ≃ Wrd A s :=
  (finCongr (congrArg (· ^ s) hc.symm)).trans (Radix.all s)

theorem decode_fast {n len : I → ℕ} {env : I → Val} (hc : card A = d)
    (hs : Short n len) (fs : FastN n env len) (idx : ∀ i, Fin (d ^ len i))
    (fi : FastN n env (fun i => (idx i).val)) :
    FastV n env (fun i => decode hc (len i) (idx i)) :=
  Radix.all_fast hs fs (A := A)
    (k := fun i => finCongr (congrArg (· ^ len i) hc.symm) (idx i)) fi

theorem bits_card (a : ℕ) : card (Bits a) = 2^a := by
  simp [Bits, ZMod.card]

theorem pair_card (G : Type) [Fintype G] (b : ℕ) :
    card (G × Bits b) = card G * 2^b := by
  rw [Fintype.card_prod, bits_card]

def liftH (h : Bits a → Bits b → G) (i : Wrd (Bits a) s) (j : Wrd (Bits b) s) : Wrd G s :=
  fun t => h (i t) (j t)

def make (half : G → G) (h : Bits a → Bits b → G) (f : Wrd (Bits a) s → Wrd (Bits b) s) :
    Frame G ((card G * 2^b)^s) ((2^a)^s) s where
  slots u :=
    let pair := decode (pair_card G b) s u
    ⟨Prod.fst ∘ pair, fun r =>
      let i := decode (bits_card a) s r
      liftH h i ((Prod.snd ∘ pair) + f i) - (half ∘ (Prod.fst ∘ pair))⟩

theorem cover (half : G → G) (h : Bits a → Bits b → G) (f : Wrd (Bits a) s → Wrd (Bits b) s)
    (hh : ∀ z, ∃ u v, h u v = z) : covers (make half h f) := by
  intro x y
  choose i j hij using fun t => hh (y t + half (x t))
  let pair : Wrd (G × Bits b) s := fun t => (x t, (j - f i) t)
  refine ⟨(decode (pair_card G b) s).symm pair, (decode (bits_card a) s).symm i, ?_⟩
  simp only [make, Equiv.apply_symm_apply]
  refine ⟨rfl, ?_⟩
  change liftH h i (j - f i + f i) - (half ∘ x) = y
  rw [sub_add_cancel]
  funext t
  exact (congrArg (· - half (x t)) (hij t)).trans (add_sub_cancel_right _ _)

theorem twice (x : Wrd (Bits a) s) : x + x = 0 := by
  funext t k
  exact (show ∀ z : ZMod 2, z + z = 0 by decide) (x t k)

theorem shift (x y : Wrd (Bits a) s) : x + (x + y) = y := by
  rw [← add_assoc, twice, zero_add]

omit [Fintype G] in
theorem local_sets (h : Bits a → Bits b → G)
    (hh : ∀ u v, ∃ S : Finset G, S.card ≤ massBit u * massBit v ∧
      ∀ i j, h i j + h (i+u) (j+v) ∈ S)
    (u : Wrd (Bits a) s) (v : Wrd (Bits b) s) :
    ∃ S : Finset (Wrd G s), S.card ≤ massWord u * massWord v ∧
      ∀ i j, liftH h i j + liftH h (i+u) (j+v) ∈ S := by
  choose S hsize hmem using fun t => hh (u t) (v t)
  refine ⟨Fintype.piFinset S, ?_, fun i j => Fintype.mem_piFinset.mpr fun t => hmem t (i t) (j t)⟩
  rw [Fintype.card_piFinset, massWord, massWord, ← prod_mul_distrib]
  exact Finset.prod_le_prod' fun t _ => hsize t

theorem count_by_sums {m k : ℕ} (F : Frame G k m s) (S : Finset (Wrd G s))
    (hS : ∀ z y, cross F z y → z + y ∈ S) : crosses F ≤ card G ^ s * S.card := by
  have hw : card (Wrd G s) = card G ^ s := by simp [Wrd]
  calc
    crosses F ≤ ∑ _z : Wrd G s, S.card := by
      refine sum_le_sum fun z _ => ?_
      rw [← card_filter]
      exact card_le_card_of_injOn (z + ·) (fun y hy => hS z y (mem_filter.mp hy).2)
        (fun _ _ _ _ he => add_left_cancel he)
    _ = _ := by rw [sum_const, card_univ, hw, smul_eq_mul]

omit [Fintype G] in
theorem add_halves (half : G → G) (hh : ∀ x, half x + half x = x)
    (x y z : Wrd G s) : x + (y - half ∘ x) + (z - half ∘ x) = y + z := by
  have he : half ∘ x + half ∘ x = x := funext fun t => hh (x t)
  calc
    _ = y + z + (x - (half ∘ x + half ∘ x)) := by abel
    _ = y + z := by rw [he, sub_self, add_zero]

theorem crossing (half : G → G) (hh : ∀ x, half x + half x = x)
    (h : Bits a → Bits b → G) (f : Wrd (Bits a) s → Wrd (Bits b) s)
    (hf : ∀ i j, f (i+j) = f i + f j)
    (S : Wrd (Bits a) s → Finset (Wrd G s))
    (hS : ∀ u i j, liftH h i j + liftH h (i+u) (j+f u) ∈ S u)
    (z y : Wrd G s) (hc : cross (make half h f) z y) :
    z + y ∈ (univ.filter (· ≠ 0)).biUnion S := by
  obtain ⟨w,r,t,hrt,rfl,rfl⟩ := hc
  let pair := decode (pair_card G b) s w
  let x := Prod.fst ∘ pair
  let v := Prod.snd ∘ pair
  let i := decode (bits_card a) s r
  let j := decode (bits_card a) s t
  have hu : i + j ≠ 0 := by
    intro he
    have hij := shift i j
    rw [he, add_zero] at hij
    exact hrt ((decode (bits_card a) s).injective hij)
  refine mem_biUnion.mpr ⟨i+j,mem_filter.mpr ⟨mem_univ _,hu⟩,?_⟩
  change x + (liftH h i (v + f i) - half ∘ x) + (liftH h j (v + f j) - half ∘ x) ∈ S (i+j)
  rw [add_halves half hh]
  have hm := hS (i+j) i (v + f i)
  rw [shift, hf, add_assoc v, shift] at hm
  exact hm

theorem bound (half : G → G) (hh : ∀ x, half x + half x = x)
    (h : Bits a → Bits b → G) (f : Wrd (Bits a) s → Wrd (Bits b) s)
    (hset : ∀ u v, ∃ S : Finset G, S.card ≤ massBit u * massBit v ∧
      ∀ i j, h i j + h (i+u) (j+v) ∈ S)
    (hp : 3^(a+b) ≤ (2^b)^2) (hf : ∀ i j, f (i+j) = f i + f j)
    (hm : (2^b)^s * (∑ u, if u = 0 then 0 else massWord u * massWord (f u)) ≤ (3^(a+b))^s) :
    crosses (make half h f) ≤ (card G * 2^b)^s := by
  choose S hsize hmem using fun u => local_sets h hset u (f u)
  refine (count_by_sums _ _ (crossing half hh h f hf S hmem)).trans ?_
  rw [mul_pow]
  refine Nat.mul_le_mul_left _ (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun u _ => hsize u).trans ?_
  rw [sum_filter]
  simp only [ne_eq, ite_not]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2^b)^s by positivity)
  refine hm.trans ((Nat.pow_le_pow_left hp s).trans ?_)
  rw [sq, mul_pow]

end FrameBuild

open FrameBuild

theorem frame_goal : FrameGoal := by
  intro a b G I _ _ half hhalf hex hp n s e f hs fs hf hm ff
  obtain ⟨h,hsurj,hset⟩ := hex
  refine ⟨fun i => make half h (f i), ?_, fun i => cover half h (f i) hsurj,
    fun i => bound half hhalf h (f i) hset hp (hf i) (hm i)⟩
  intro J p env u he hu
  have sp := hs.comp p
  have fp : FastN (n ∘ p) env (s ∘ p) := pullFast p he fs
  have pair := decode_fast (pair_card G b) sp fp u hu
  have fx := FastV.map sp fp pair Prod.fst
  have fv := FastV.map sp fp pair Prod.snd
  refine ⟨fx, ?_⟩
  intro K q aux r hd hr
  have sq := sp.comp q
  have fq : FastN ((n ∘ p) ∘ q) aux ((s ∘ p) ∘ q) := pullFast q hd fp
  have fi := decode_fast (bits_card a) sq fq r hr
  have fval := ff (p ∘ q) (fun k => decode (bits_card a) (s (p (q k))) (r k))
    (pullFast q hd he) fi
  have fhalf := FastV.map sp fp fx half
  have add := FastV.add sq fq (y := fun k => f (p (q k))
    (decode (bits_card a) (s (p (q k))) (r k)))
    (x := fun k => Prod.snd ∘ decode (pair_card G b) (s (p (q k))) (u (q k)))
    (pullFast q hd fv) fval
  exact FastV.sub sq fq (FastV.zip sq fq fi add h)
    (y := fun k => half ∘ (Prod.fst ∘ decode (pair_card G b) (s (p (q k))) (u (q k))))
    (pullFast q hd fhalf)

end Boost.Mid
