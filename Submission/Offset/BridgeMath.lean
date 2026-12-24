/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.BridgePack

noncomputable section
open scoped Classical
open Finset
namespace Boost.Offset.Bridge

variable {p n d a b w c s j : ℕ} [NeZero p]

def keys (H : Rows p ((a+b+w)*s) d) (V : Fin n → Fin d → ℤ) :=
  fun i => key (hash H (V i))

def colors (c s : ℕ) (G : Rows p j d) (V : Fin n → Fin d → ℤ) :=
  fun i => paint c s (hash G (V i))

theorem keys_inj {H : Rows p ((a+b+w)*s) d} {V : Fin n → Fin d → ℤ} {S : Finset (Fin n)}
    (h : Set.InjOn (hash H ∘ V) ↑S) : Set.InjOn (keys H V) ↑S :=
  fun _ hx _ hy he => h hx hy (key_inj he)

def job (c : ℕ) (T : Trial n d) (H : Rows p ((a+b+w)*s) d) (G : Rows p j d)
    (f g : Fin n → ℤ) (z : Wrd (Block p w) s) : Job (Head p a b) (Block p w) (Block p c) s where
  f x u := fetch T.Ls (keys H T.L) (colors c s G T.L) 0 (addr x u)
  g y u := fetch T.Rs (keys H T.R) (colors c s G T.R) 0 (addr y (z-u))
  wf x u := fetch T.Ls (keys H T.L) f 0 (addr x u)
  wg y u := fetch T.Rs (keys H T.R) g 0 (addr y (z-u))
  tag k := fetch T.Us (keys H T.U) (colors c s G T.U) 0 (addr k z)

variable (T : Trial n d) (H : Rows p ((a+b+w)*s) d) (G : Rows p j d)

def X (i : Fin n) := front (pref (hash H (T.U i)))
def Z (i : Fin n) := pack (suff (hash H (T.U i)))
def coord (r : Record n) := pack (suff (hash H (T.L r.1)))

theorem aligned (hj : j ≤ c*s) (q : Request p n ((a+b)*s)) (r : Record n) (u : Wrd (Block p w) s)
    (hl : r.1 ∈ T.Ls) (hr : r.2 ∈ T.Rs) :
    r ∈ records T H G q ∧ coord T H r = u ↔
    keys H T.L r.1 = addr (front q.2) u ∧
    keys H T.R r.2 = addr (X T H q.1 - front q.2) (Z T H q.1 - u) ∧
    colors c s G T.L r.1 + colors c s G T.R r.2 = colors c s G T.U q.1 := by
  rw [mem_records]
  simp only [hl,hr,true_and,keys,key,addr_eq,front_inj.eq_iff,colors,← paint_add,
    (paint_inj hj).eq_iff,coord,X,Z]
  constructor
  · rintro ⟨⟨hp,hh,hg⟩,rfl⟩
    rw [← hh,pref_add,suff_add, hp]
    have hf (x y : Block p ((a+b)*s)) : front (x+y) = front x + front y := rfl
    have hs (x y : Block p (w*s)) : pack (x+y) = pack x + pack y := rfl
    simp [hf,hs,hg]
  · rintro ⟨⟨hp,rfl⟩,⟨hx,hz⟩,hg⟩
    refine ⟨⟨hp,hash_eq_iff.mpr ⟨?_,?_⟩,hg⟩,rfl⟩
    · rw [pref_add,hp]
      apply front_inj
      exact add_comm _ _ |>.trans (eq_sub_iff_add_eq.mp hx)
    · rw [suff_add]
      apply pack_inj
      exact add_comm _ _ |>.trans (eq_sub_iff_add_eq.mp hz)

theorem count_eq (hj : j ≤ c*s) (hu : Unique T H) (q : Request p n ((a+b)*s)) (hq : q.1 ∈ T.Us)
    (f g : Fin n → ℤ) :
    (job c T H G f g (Z T H q.1)).count (front q.2) (X T H q.1 - front q.2) = channel T H G q f g := by
  let D := job c T H G f g (Z T H q.1)
  let x := front q.2
  let y := X T H q.1 - x
  let z := Z T H q.1
  let val := fun u => if D.f x u + D.g y u = D.tag (x+y) then D.wf x u * D.wg y u else 0
  have ht : D.tag (x+y) = colors c s G T.U q.1 := by
    rw [show x+y = X T H q.1 from add_sub_cancel ..]
    exact fetch_hit _ _ _ _ (keys_inj hu.2.2) hq rfl
  have term (l r : Fin n) (u : Wrd (Block p w) s) (hl : l ∈ T.Ls) (hr : r ∈ T.Rs)
      (kl : keys H T.L l = addr x u) (kr : keys H T.R r = addr y (z-u)) :
      val u = if (l,r) ∈ records T H G q ∧ coord T H (l,r) = u then f l * g r else 0 := by
    have lf : D.f x u = colors c s G T.L l := fetch_hit _ _ _ _ (keys_inj hu.1) hl kl
    have rf : D.g y u = colors c s G T.R r := fetch_hit _ _ _ _ (keys_inj hu.2.1) hr kr
    have lw : D.wf x u = f l := fetch_hit _ _ _ _ (keys_inj hu.1) hl kl
    have rw' : D.wg y u = g r := fetch_hit _ _ _ _ (keys_inj hu.2.1) hr kr
    unfold val
    rw [ht,lf,rf,lw,rw']
    simp only [aligned T H G hj q (l,r) u hl hr,show keys H T.L l = addr (front q.2) u from kl,
      show keys H T.R r = addr (X T H q.1 - front q.2) (Z T H q.1 - u) from kr,true_and]
  have hi : Set.InjOn (coord T H) ↑(records T H G q) := by
    intro r hr r' hr' he
    exact records_inj hu hr hr' (hash_eq_iff.mpr
      ⟨(mem_records.mp hr).2.2.1.trans (mem_records.mp hr').2.2.1.symm, pack_inj he⟩)
  rw [Job.count]
  trans ∑ u, val u
  · apply sum_congr rfl
    intro u _
    unfold val
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  symm
  calc
    _ = ∑ r ∈ records T H G q, val (coord T H r) := by
      apply sum_congr rfl
      intro r hr
      obtain ⟨hl,hrr,_⟩ := mem_records.mp hr
      obtain ⟨kl,kr,_⟩ := (aligned T H G hj q r _ hl hrr).mp ⟨hr,rfl⟩
      exact ((term _ _ _ hl hrr kl kr).trans (if_pos ⟨hr,rfl⟩)).symm
    _ = ∑ u ∈ (records T H G q).image (coord T H), val u := (sum_image hi).symm
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro u _ hn
      by_cases hl : found T.Ls (keys H T.L) (addr x u)
      · by_cases hr : found T.Rs (keys H T.R) (addr y (z-u))
        · obtain ⟨l,hl,kl⟩ := hl
          obtain ⟨r,hr,kr⟩ := hr
          rw [term l r u hl hr kl kr,if_neg]
          exact fun h => hn (mem_image.mpr ⟨(l,r),h⟩)
        · have hz : D.wg y u = 0 := fetch_miss _ _ _ _ hr
          simp [val,hz]
      · have hz : D.wf x u = 0 := fetch_miss _ _ _ _ hl
        simp [val,hz]

end Boost.Offset.Bridge
