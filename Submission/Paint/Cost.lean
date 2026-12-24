/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Paint.Mix

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Paint
open Joint Offset Tensor Shell Turn Pocket Strip
open Mid (Bits)

set_option synthInstance.maxSize 1024

variable {G E U C I : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup C]
  [Fintype G] [Fintype E] [Fintype C] {p a l j s : ℕ} [Fact p.Prime]

def fee (A : (G × E) ≃+ Vec p a) (D : Jobs G E (Vec p l × C) s)
    (M : Rows p j (a*s+1)) (r : Wrd (G × E × Vec p l) s) (y : Wrd G s) : ℕ :=
  ∑ w : Wrd E s, if push M (addr A (site r)) = front j (Packing.unpack (snd (snd r) -
    (fst ((D 0).f (fst r-y) (fst (snd r)+w)) + fst ((D 0).g y w)))) then 1 else 0

def FeeGoal : Prop := ∀ {G E C I : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup C]
    [Fintype G] [Fintype E] [Fintype C] {p a l cost : ℕ} [Fact p.Prime]
    {n s j : I → ℕ} {e : I → Val} (A : (G × E) ≃+ Vec p a) (D : ∀ i, Jobs G E (Vec p l × C) (s i))
    (M : ∀ i, Rows p (j i) (a*s i+1)),
    addition (G × G × E × Vec p l) cost → card (G × G × E × Vec p l) ≤ cost →
    Short n s → FastN n e s → JobsOK n e D → MatrixOK n (fun i => a*s i+1) e j M →
    (∀ i, j i ≤ l*s i) →
    ∃ d, Can n e (fun i => cost^s i) d ∧
      ∀ {J : Type} (u : J → I) {env : J → Val} (r : ∀ z, Wrd (G × E × Vec p l) (s (u z)))
        (y : ∀ z, Wrd G (s (u z))), Fast (n ∘ u) env (d ∘ u) → FastV (n ∘ u) env r →
        FastV (n ∘ u) env y → FastN (n ∘ u) env (fun z => fee A (D (u z)) (M (u z)) (r z) (y z))

variable {n m : I → ℕ} {env : I → Val}

theorem addr_fast (A : (G × E) ≃+ Vec p a) (hs : Short n m) (fs : FastN n env m)
    {x : ∀ i, Wrd (G × E) (m i)} (fx : FastV n env x) : FastV n env (fun i => addr A (x i)) := by
  have one : Short n (fun _ => 1) := Short.const 1
  have fy := Packing.fast_unpack hs fs (FastV.map hs fs fx A)
  apply (BasisSearch.append_fast (hs.mul a) ((FastN.const a).mul fs) one (FastN.const 1)
    _ _ fy (FastV.const one (FastN.const 1) (1 : ZMod p))).congr
  intro i
  apply congrArg vec
  funext j
  dsimp only [addr]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [Fin.snoc_last,show Fin.last (a*m i) = Fin.natAdd (a*m i) (0 : Fin 1) by ext; simp, Fin.append_right]
  · rw [Fin.snoc_castSucc,show k.castSucc = Fin.castAdd 1 k by rfl,Fin.append_left]

end Boost.Paint
