/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Pass

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell.PassBuild
open Joint Offset Tensor Strip

variable {p a c j : ℕ} [Fact p.Prime] {X Y Z : Type}
  (D : Pass X Y Z p a c) (R : Rows p j a)

def lhs (y : Y) := Join.code (D.kl y) (Radix.code (front j (D.vl y) - push R (D.dl y)))
def rhs (z : Z) := Join.code (D.kr z) (Radix.code (front j (D.vr z) - push R (D.dr z)))

def src (x : X) := D.dl (D.left x) - D.dr (D.right x)
def dst (x : X) := D.vl (D.left x) - D.vr (D.right x)

abbrev live := {x : X // push R (src D x) = front j (dst D x)}
abbrev matchesAt := {q : Y × Z // lhs D R q.1 = rhs D R q.2}

theorem match_iff (y : Y) (z : Z) :
    lhs D R y = rhs D R z ↔ D.kl y = D.kr z ∧
      push R (D.dl y - D.dr z) = front j (D.vl y - D.vr z) := by
  have sub : front j (D.vl y - D.vr z) = front j (D.vl y) - front j (D.vr z) := by
    funext i
    simp only [front, Pi.sub_apply]
    split <;> simp
  rw [lhs, rhs, Join.code_eq, Radix.code_injective.eq_iff, sub, BasisSearch.push_sub]
  exact and_congr_right fun _ => by
    constructor <;> intro he <;> linear_combination (norm := abel) -he

def pairOf (x : live D R) : matchesAt D R :=
  ⟨(D.left x.val, D.right x.val), (match_iff D R _ _).mpr ⟨D.key _, x.property⟩⟩

def bij : live D R ≃ matchesAt D R := by
  apply Equiv.ofBijective (pairOf D R)
  constructor
  · intro x x' h
    exact Subtype.ext (D.inj _ _ (congrArg (fun q => q.val.1) h) (congrArg (fun q => q.val.2) h))
  · rintro ⟨⟨y,z⟩,h⟩
    obtain ⟨key,hit⟩ := (match_iff D R y z).mp h
    obtain ⟨x,hx,hz⟩ := D.glue y z key
    refine ⟨⟨x,?_⟩,Subtype.ext (Prod.ext hx hz)⟩
    simpa only [src,dst,hx,hz] using (show push R (D.dl y - D.dr z) = front j (D.vl y - D.vr z) from hit)

theorem card_matches [Fintype X] [Fintype Y] [Fintype Z] :
    card (matchesAt D R) = assess (fun _ => 1) (src D) (dst D) R := by
  rw [← Fintype.card_congr (bij D R), Fintype.card_subtype, Finset.card_filter]
  rfl

abbrev allHits (M : Rows p c a) := {x : X // push M (src D x) = dst D x}

def full (M : Rows p c a) : allHits D M ≃ matchesAt D M :=
  (Equiv.subtypeEquiv (Equiv.refl X) (p := fun x =>
    push M (D.dl (D.left x) - D.dr (D.right x)) = D.vl (D.left x) - D.vr (D.right x))
    (q := fun x => push M (src D x) = front c (dst D x)) (fun x => by
      have hf : front c (dst D x) = dst D x := by funext i; simp [front]
      rw [Equiv.refl_apply, hf]; rfl)).trans (bij D M)

theorem full_val (M : Rows p c a) (q : matchesAt D M) :
    (D.left ((full D M).symm q).val, D.right ((full D M).symm q).val) = q.val :=
  congrArg Subtype.val ((full D M).apply_symm_apply q)

omit [Fact p.Prime] in
include D in
theorem size [Fintype X] [Fintype Y] [Fintype Z] : card X ≤ card Y * card Z := by
  rw [← Fintype.card_prod]
  exact Fintype.card_le_of_injective (fun x => (D.left x, D.right x))
    fun x x' h => D.inj x x' (congrArg Prod.fst h) (congrArg Prod.snd h)

abbrev Gap (p : ℕ) [Fact p.Prime] := {d : ZMod p // d ≠ 0}

def splitKey (k : ℕ) (v : Vec p a) (i : Fin a) (d : ZMod p) :=
  Join.code k (Join.code i.val (Join.code (Radix.code (front i.val v)) (enc (v i + d))))

def First (v w : Vec p a) (i : Fin a) := front i.val v = front i.val w ∧ v i ≠ w i

theorem before {v w : Vec p a} {i r : Fin a} (h : First v w i) (lt : r < i) : v r = w r := by
  have eq := congrFun h.1 ⟨r.val,lt⟩
  simpa [front] using eq

theorem unique {v w : Vec p a} {i r : Fin a} (h : First v w i) (g : First v w r) : i = r := by
  rcases lt_trichotomy i r with lt|eq|gt
  · exact False.elim (h.2 (before g lt))
  · exact eq
  · exact False.elim (g.2 (before h gt))

theorem exists_first {v w : Vec p a} (ne : v ≠ w) : ∃ i, First v w i := by
  let s := Finset.univ.filter (fun i => v i ≠ w i)
  have nonempty : s.Nonempty := by
    obtain ⟨r,hr⟩ := Function.ne_iff.mp ne
    exact ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  refine ⟨s.min' nonempty, ?_, (Finset.mem_filter.mp (s.min'_mem nonempty)).2⟩
  funext r
  have ha := r.isLt.trans (s.min' nonempty).isLt
  simp only [front, dif_pos ha]
  by_contra neq
  exact (not_le.mpr r.isLt) (show (s.min' nonempty).val ≤ r.val from
    s.min'_le ⟨r.val,ha⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, neq⟩))

abbrev Active := {x : X // D.dl (D.left x) ≠ D.dr (D.right x)}

def cut (x : Active D) := (exists_first x.property).choose

theorem cut_spec (x : Active D) : First (D.dl (D.left x.val)) (D.dr (D.right x.val)) (cut D x) :=
  (exists_first x.property).choose_spec

def gap (x : Active D) : Gap p :=
  ⟨D.dl (D.left x.val) (cut D x) - D.dr (D.right x.val) (cut D x),
    sub_ne_zero.mpr (cut_spec D x).2⟩

def splitPass : Pass (Active D) (Y × Fin a × Unit) (Z × Fin a × Gap p) p a c where
  left x := (D.left x.val, cut D x, ())
  right x := (D.right x.val, cut D x, gap D x)
  kl y := splitKey (D.kl y.1) (D.dl y.1) y.2.1 0
  kr z := splitKey (D.kr z.1) (D.dr z.1) z.2.1 z.2.2.val
  vl y := D.vl y.1
  vr z := D.vr z.1
  dl y := D.dl y.1
  dr z := D.dr z.1
  key x := by
    simp only [splitKey, D.key, (cut_spec D x).1, gap, add_zero, add_sub_cancel]
  inj x x' left right := Subtype.ext (D.inj _ _ (congrArg Prod.fst left) (congrArg Prod.fst right))
  glue := by
    rintro ⟨y,i,⟨⟩⟩ ⟨z,r,d⟩ h
    simp only [splitKey, Join.code_eq, Fin.val_inj, add_zero, enc_injective.eq_iff] at h
    obtain ⟨key,rfl,hf,hd⟩ := h
    have pref := Radix.code_injective hf
    obtain ⟨x,rfl,rfl⟩ := D.glue y z key
    have first : First (D.dl (D.left x)) (D.dr (D.right x)) i := by
      refine ⟨pref, fun eq => d.property ?_⟩
      exact add_left_cancel (hd.symm.trans (eq.trans (add_zero _).symm))
    let q : Active D := ⟨x,fun he => first.2 (congrFun he i)⟩
    have hi := unique (cut_spec D q) first
    refine ⟨q,Prod.ext rfl (Prod.ext hi rfl),Prod.ext rfl (Prod.ext hi (Subtype.ext ?_))⟩
    change D.dl (D.left x) (cut D q) - D.dr (D.right x) (cut D q) = d.val
    rw [hi,hd,add_sub_cancel_left]

def uncut (M : Rows p c a) : allHits (splitPass D) M ≃ D.hits M where
  toFun x := ⟨x.val.val,x.val.property,x.property⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Boost.Shell.PassBuild
