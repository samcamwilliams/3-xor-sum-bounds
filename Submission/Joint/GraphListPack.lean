/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.Graph
import Submission.Offset.BridgePack

noncomputable section
open scoped Classical
namespace Boost.Joint.Packing
open Offset

variable {p r c w s : ℕ}

def unpack (x : Blocks p w s) : Vec p (w*s) :=
  fun i => x (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1

@[simp] theorem pack_unpack (x : Blocks p w s) : Bridge.pack (unpack x) = x := by
  funext i j
  simp [Bridge.pack, unpack]

def enc (x : Blocks p r s) (y : Blocks p c s) : Vec p ((r+c)*s) :=
  unpack (fun i => Fin.append (x i) (y i))

def dec (v : Vec p ((r+c)*s)) : Blocks p r s × Blocks p c s :=
  (fun i j => Bridge.pack v i (Fin.castAdd c j), fun i j => Bridge.pack v i (Fin.natAdd r j))

@[simp] theorem dec_enc (x : Blocks p r s) (y : Blocks p c s) : dec (enc x y) = (x,y) := by
  simp [enc, dec, Fin.append_left, Fin.append_right]

@[simp] theorem enc_dec (v : Vec p ((r+c)*s)) : enc (dec v).1 (dec v).2 = v := by
  apply Bridge.pack_inj
  rw [enc,pack_unpack]
  funext i j
  cases j using Fin.addCases with
  | left j => rw [Fin.append_left]; rfl
  | right j => rw [Fin.append_right]; rfl

theorem enc_eq {x x' : Blocks p r s} {y y' : Blocks p c s} :
    enc x y = enc x' y' ↔ x=x' ∧ y=y' := by
  constructor
  · intro h
    simpa using congrArg (dec (r := r) (c := c) (s := s)) h
  · rintro ⟨rfl,rfl⟩; rfl

theorem enc_add (x : Blocks p r s) (y : Blocks p c s) (x' : Blocks p r s) (y' : Blocks p c s) :
    enc x y + enc x' y' = enc (x+x') (y+y') := by
  apply Bridge.pack_inj
  have h (v w : Vec p ((r+c)*s)) : Bridge.pack (v+w) = Bridge.pack v + Bridge.pack w := rfl
  rw [h,enc,enc,enc,pack_unpack,pack_unpack,pack_unpack]
  funext i j
  cases j using Fin.addCases <;> simp [Fin.append_left,Fin.append_right]

variable {I : Type} {n s : I → ℕ} {e : I → Val} [Fact p.Prime]

theorem fast_unpack (hs : Short n s) (fs : FastN n e s)
    {x : ∀ i, Blocks p w (s i)} (hx : FastV n e x) : FastV n e (fun i => unpack (x i)) := by
  let l (i : I) := w*s i
  let k (j : Idx l) : Fin w × Fin (s j.1) := finProdFinEquiv.symm j.2
  have fk : FastN (n ∘ Sigma.fst) (ext e l) (fun j => (k j).1.val) :=
    FastN.div FastN.idx (Fast.extend fs l) (hs.mul w).poly.index (hs.poly.comp Sigma.fst)
  have fj : FastN (n ∘ Sigma.fst) (ext e l) (fun j => (k j).2.val) :=
    FastN.mod FastN.idx (Fast.extend fs l) (hs.mul w).poly.index (hs.poly.comp Sigma.fst)
  have hv : FastV (n ∘ Sigma.fst) (ext e l) (s := s ∘ Sigma.fst) (fun j => x j.1) := Fast.extend hx l
  have fx := hv.get (fun j => (k j).2) fj (hs.poly.comp Sigma.fst)
  apply FastV.tab ((FastN.const w).mul fs) (hs.mul w).slow
  let get (t : ℕ) (z : Vec p w) := if h : t < w then z ⟨t,h⟩ else 0
  refine (fk.table (fun j => (k j).1.isLt)
    (fun j t => item (get t (x j.1 (k j).2))) (fun t => fx.map (get t))).congr ?_
  intro j
  simp only [get,dif_pos (k j).1.isLt]
  rfl

theorem fast_enc (hs : Short n s) (fs : FastN n e s)
    {x : ∀ i, Blocks p r (s i)} {y : ∀ i, Blocks p c (s i)} (hx : FastV n e x) (hy : FastV n e y) :
    FastV n e (fun i => enc (x i) (y i)) :=
  fast_unpack hs fs (FastV.zip hs fs hx hy (fun u v => Fin.append u v))

theorem fast_dec (hs : Short n s) (fs : FastN n e s)
    {v : ∀ i, Vec p ((r+c)*s i)} (hv : FastV n e v) :
    FastV n e (fun i => (dec (v i)).1) ∧ FastV n e (fun i => (dec (v i)).2) := by
  have ht := Bridge.fast_pack hs fs hv
  exact ⟨FastV.map hs fs ht (fun u j => u (Fin.castAdd c j)),
    FastV.map hs fs ht (fun u j => u (Fin.natAdd r j))⟩

end Boost.Joint.Packing
