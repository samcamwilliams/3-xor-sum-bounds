/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Phase.Invariant
import Submission.Phase.Filter
import Submission.Phase.Burn

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell
open Turn Turn.Tilt Pocket Pocket.Placement
open Mid (Bits)
open Joint (Vec)
open Mid.FrameBuild (bits_card)
open Wheel.Sites (Site)

set_option maxHeartbeats 3000000

open Lock
variable {n : ℕ}

variable {tdim adim hdim loss : ℕ}

abbrev Board7 (p c u l n t h loss gain : ℕ) [Fact p.Prime] :=
  Board (Vec p c) (Vec p u × Vec p l) (630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) (Nat.pair t (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n)) h t (2^(1425818826409217809901330090072395636042775758724408193878598949899840919979815757674827037121732976*n-gain+loss+7))

abbrev XX (n t : ℕ) := RBits (630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) (Nat.pair t (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n))
abbrev Tag (t : ℕ) := Septs t
abbrev Lab (h : ℕ) := Septs h
abbrev Cell (n t : ℕ) := Body (630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) (Nat.pair t (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n))

private theorem total7 (hc : Valid) (hn : 65536 ≤ n) (ht : 7^tdim ≤ 2^(43980750137441719304197615694173917115275403164846166623083395963833562479678350936628681387366816*n))
    (ha : 7^adim ≤ 2^(325275808493392476684408816953468530832462696505197908624491823630472196614058077997883757168413426*n)) :
    (7:ℚ)^tdim * 2^(630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n+1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n) + 7^adim * (7^tdim * ((site hc n).diag + 7^tdim * (site hc n).mix)) ≤
      7^tdim * 2^(630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n+1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n+3) := by
  have ht' : (7:ℚ)^tdim ≤ 2^(43980750137441719304197615694173917115275403164846166623083395963833562479678350936628681387366816*n) := by exact_mod_cast ht
  have ha' : (7:ℚ)^adim ≤ 2^(325275808493392476684408816953468530832462696505197908624491823630472196614058077997883757168413426*n) := by exact_mod_cast ha
  have d := diag_bound hc diag_local n
  have m := mul_le_mul ht' (mix_bound hc mix_local n hn) (site hc n).mix_nn (by positivity)
  rw [← pow_add, show 43980750137441719304197615694173917115275403164846166623083395963833562479678350936628681387366816*n+(1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801+261490863549543115717413608365398675350487134988128264344246747316663585998906337834854878065916359)*n = (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801+305471613686984835021611224059572592465762538152974430967330143280497148478584688771483559453283175)*n by omega] at m
  rw [mul_left_comm ((7:ℚ)^adim), ← mul_add]
  have h := (mul_le_mul_of_nonneg_left (add_le_add d m) (show 0 ≤ (7:ℚ)^adim by positivity)).trans
      (mul_le_mul_of_nonneg_right ha' (by positivity))
  refine mul_le_mul_of_nonneg_left ((add_le_add (le_refl _) h).trans ?_) (by positivity)
  rw [mul_add,← pow_add, show 325275808493392476684408816953468530832462696505197908624491823630472196614058077997883757168413426*n+(1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801+305471613686984835021611224059572592465762538152974430967330143280497148478584688771483559453283175)*n=630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n+1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n by omega,pow_add (2:ℚ) _ 3]
  linarith [show (0:ℚ) ≤ 2^(630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n+1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n) by positivity]

theorem make {p c u l a b r h k j : ℕ} [Fact p.Prime] (hn : 65536 ≤ n)
    (hsize : hdim = tdim+adim) (ht : 7^tdim ≤ 2^(43980750137441719304197615694173917115275403164846166623083395963833562479678350936628681387366816*n)) (ha : 7^adim ≤ 2^(325275808493392476684408816953468530832462696505197908624491823630472196614058077997883757168413426*n))
    (bottom : 2^(369256558630834195988606432647642447947738099670044075247575219594305759093736428934512438555780242*n) ≤ 7^hdim * 2^loss)
    (A : Vec p c ≃+ Vec p a × Vec p b)
    (hp : 7 ≤ p) (eq : b+(u+l) = j+k)
    (I : Phase.Income (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n) (630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) (250156376414658612369391272432266309553605493604229443214727253361473302370553405096101542041449486*n))
    (fits : ∀ s, Phase.Fits I (rowIdx blue_card s) (srcIdx blue_card s))
    (rich : Phase.Rich I p a j b h r) (dg : I.drop ≤ 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*n) (hg : I.gain ≤ 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*n)
    (htg : 2^(k*(Nat.log 2 p+1)+1) ≤ 7^tdim) :
    ∃ (B : Board7 p c u l n tdim hdim loss I.gain) (inst : Paint.Roster B) (row : Vec p c × Vec p u × Vec p l → XX n tdim),
      @Paint.Thins _ _ _ _ _ _ _ _ _ B inst I.drop ∧ Paint.Canonical B row ∧
      (∀ u v, (B.loc u).1 = (B.loc v).1 → (A u.1.1).1 = (A v.1.1).1) ∧
      B.rotor.reps (2^(1425818826409217809901330090072395636042775758724408193878598949899840919979815757674827037121732976*n+loss+5)) ∧ (∑ d, B.rotor.area d) ≤ 2^(1795075385040052005889936522720038083990513858394452269126174169494146679073552186609339475677513218*n+5) ∧
      (∑ d, (B.dual d).card) ≤ 2^(630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n-I.drop+369256558630834195988606432647642447947738099670044075247575219594305759093736428934512438555780242*n+5) ∧ (B.dual 0).card ≤ 2^(630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) := by
  let hc : Valid := blue_card
  let E := Site.split hsize
  let Z : XX n tdim ≃ Tag tdim × X n := Fintype.equivOfCardEq (by
    rw [rbits_card,Nat.unpair_pair]; rw [Fintype.card_prod,septs_card,bits_card])
  let D (F : Tag tdim → Form n) (d : Lab hdim) (v : Shifts n) := toll hc F (E d).1 v
  have top : 7^hdim ≤ 2^(369256558630834195988606432647642447947738099670044075247575219594305759093736428934512438555780242*n) := by
    rw [hsize,pow_add]; exact (Nat.mul_le_mul ht ha).trans_eq (by rw [← pow_add]; congr 1; omega)
  have hz (F : Tag tdim → Form n) : D F 0 0 ≤ 2^(630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n-I.drop) := by
    simp only [D,map_zero,Prod.fst_zero]; exact toll_zero hc F dg ht
  obtain ⟨F,L,hA,hD,off⟩ := assemble (f := 630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) (b := 1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n) (site hc n) E Z (Equiv.refl _)
    D hz (fun F d => toll_avg hc F dg ht (E d).1) (total7 hc hn ht ha) (Nat.sub_le ..)
    Phase.Penalty (Phase.penalty_bound hg top)
  let P := (site hc n).buildRotor (f := 630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) (b := 1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n) E F Z (Equiv.refl _) L
  have area : (∑ d, P.area d) ≤ 2^(1795075385040052005889936522720038083990513858394452269126174169494146679073552186609339475677513218*n+5) := by
    refine hA.trans ((Nat.mul_le_mul_right _ ht).trans_eq ?_)
    rw [← pow_add]; congr 1; omega
  have dual : (∑ d, D F d (L d)) ≤ 2^(630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n-I.drop+369256558630834195988606432647642447947738099670044075247575219594305759093736428934512438555780242*n+5) := by
    refine hD.trans ((Nat.mul_le_mul_right _ top).trans_eq ?_)
    rw [← pow_add]; congr 1; omega
  have reps := P.reps_of_area (r := 2^(1425818826409217809901330090072395636042775758724408193878598949899840919979815757674827037121732976*n+loss+5)) (by
    refine area.trans ?_
    rw [show 1795075385040052005889936522720038083990513858394452269126174169494146679073552186609339475677513218*n+5 = 1425818826409217809901330090072395636042775758724408193878598949899840919979815757674827037121732976*n+5+369256558630834195988606432647642447947738099670044075247575219594305759093736428934512438555780242*n by omega,pow_add 2 _ (369256558630834195988606432647642447947738099670044075247575219594305759093736428934512438555780242*n)]
    refine (Nat.mul_le_mul_left _ bottom).trans_eq ?_
    rw [mul_comm (7^hdim),← mul_assoc,← pow_add,add_right_comm])
  have tcard : p^k * 2 ≤ card (Tag tdim) := by
    rw [septs_card]
    have he := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two p).le k
    rw [← pow_mul, mul_comm] at he
    refine (Nat.mul_le_mul_right _ he).trans ?_
    rw [← pow_succ]; exact htg
  obtain ⟨T,lab,xW,yW,hxW⟩ := Phase.offer Phase.complete hp I (rowIdx hc ∘ F) (srcIdx hc ∘ F)
    (fun i => fits (F i)) rich tcard
  let kw := Function.extend lab (id : Vec p k → Vec p k) 0
  let aux (x y : ℕ) : Vec p (x+y) ≃+ Vec p x × Vec p y :=
    { toEquiv := (Fin.appendEquiv x y).symm, map_add' := by intros; rfl }
  let move' : Vec p (j+k) ≃+ Vec p (b+(u+l)) := by rw [eq]
  let g := ((aux j k).symm.trans move').trans (aux b (u+l))
  let split := aux u l
  let cast : (Vec p a × Vec p b × Vec p (u+l)) ≃+ Vec p c × Vec p u × Vec p l :=
    { toFun := fun z => (A.symm (z.1,z.2.1),split z.2.2)
      invFun := fun z => ((A z.1).1,(A z.1).2,split.symm z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp
      map_add' := by intro x y; simp; exact map_add A.symm (x.1,x.2.1) (y.1,y.2.1) }
  let Xr (i : Tag tdim) (w : Vec p k) (x : X n) :=
    cast (tally T (rowIdx hc (F i)) x, g (tally (xW i) id x,w))
  let Yr (i : Tag tdim) (y : Y n) :=
    -A.symm (tally T (srcIdx hc (F i)) y,tally (yW i) id y)
  have xd (i : Tag tdim) (x y z : X n)
      (hh : ∀ k, (x k = y k ∧ z k = 0) ∨ (x k = z k ∧ y k = 0)) :
      Xr i (kw i) x = Xr i 0 y + Xr i (kw i) z := by
    unfold Xr
    rw [tally_add _ _ _ _ _ hh,tally_add id _ _ _ _ hh, ← map_add]
    simp [← map_add]
  have yd (i : Tag tdim) (x y z : Y n)
      (hh : ∀ k, (x k = y k ∧ z k = 0) ∨ (x k = z k ∧ y k = 0)) :
      Yr i x = Yr i y + Yr i z := by
    unfold Yr
    rw [tally_add _ _ _ _ _ hh,tally_add id _ _ _ _ hh, ← neg_add, ← map_add]
    rfl
  let tag (x : XX n tdim) := (Z x).1
  let next (d : Lab hdim) (i : Tag tdim) := (E d).1 + i
  let R (x : XX n tdim) := Xr (tag x) (kw (tag x)) (arrange hc (F (tag x)) (Z x).2)
  let K (w : Cell n tdim) := Yr (tag w.1) (readY hc (F (tag w.1)) w.2)
  have hrun (d : Lab hdim) (w : Cell n tdim) : Z (P.run d w).1 = (next d (tag w.1),
      (move hc (F (tag w.1)) (F (next d (tag w.1))) (L d) ((Z w.1).2,w.2)).1) :=
    Z.apply_symm_apply _
  let sep : Separate P R tdim := {
    tag := tag
    mask := fun d w => trim hc (F (tag w.1)) (F (next d (tag w.1))) (L d) w.2
    unit := fun d i y => Xr (next d i) 0 (fromY hc (F i) (F (next d i)) (L d) y)
    base := fun d w => Xr (next d (tag w.1)) (kw (next d (tag w.1)))
      (fromZ hc (F (tag w.1)) (F (next d (tag w.1))) (L d) (Z w.1).2)
    split := by
      intro d w
      simp only [R,tag,view,hrun]
      exact xd _ _ _ _ (partition hc (F (tag w.1)) (F (next d (tag w.1))) (L d) (Z w.1).2 w.2)
    inj := by
      rintro d ⟨x,y⟩ ⟨z,v⟩ hm hv
      have hx : x = z := congrArg Prod.fst hv
      subst z
      have hv' := congrArg Prod.snd hv
      exact Prod.ext rfl (Placement.recover hc (F (tag x)) (F (next d (tag x))) (L d)
        (Z x).2 y v hm hv')
    glue := by
      rintro d ⟨x,y⟩ ⟨z,v⟩ (he : tag x = tag z)
      obtain ⟨m,hm,hv⟩ := glue hc (F (tag z)) (F (next d (tag z))) (L d) (Z z).2 y v
      refine ⟨(z,m), ?_, Prod.ext rfl hv⟩
      simpa only [he] using hm }
  let good (i : Tag tdim) (w : Word n) := I.keep (rowIdx hc (F i)) (srcIdx hc (F i))
    (arrange hc (F i) w.1) (readY hc (F i) w.2)
  let usable (w : Cell n tdim) := good (tag w.1) ((Z w.1).2,w.2)
  have stable (d : Lab hdim) (w : Cell n tdim) : usable w → usable (P.run d w) := by
    simp only [usable,good,tag,hrun]
    exact (keep_move hc (F (tag w.1)) (F (next d (tag w.1))) (L d) I (Z w.1).2 w.2).mpr
  have few : card {w // usable w} ≤ 7^tdim * 2^(1751094634902610286585738907025864166875238455229606102503090773530313116593873835672710794290146402*n-I.gain) := by
    let embed (w : {w // usable w}) : Σ i, {z // good i z} :=
      ⟨tag w.val.1,((Z w.val.1).2,w.val.2),w.property⟩
    have hi : Function.Injective embed := by
      let back (s : Σ i, {z // good i z}) := (Z.symm (s.1,s.2.val.1),s.2.val.2)
      intro x y he
      apply Subtype.ext
      simpa [back,embed,tag] using congrArg back he
    refine (Fintype.card_le_of_injective embed hi).trans ?_
    rw [Fintype.card_sigma]
    refine (Finset.sum_le_sum (fun i _ => card_keep hc (F i) I rich.pos rich.cost)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,septs_card,smul_eq_mul]
  have off' : (∑ d ∈ Finset.univ.erase 0, Phase.Penalty (L d)) ≤ 2^(1751094634902610286585738907025864166875238455229606102503090773530313116593873835672710794290146402*n-I.gain+6) := by
    rw [← Finset.filter_ne']
    exact off
  obtain ⟨rep,hr⟩ := Phase.burn hc E F Z L (r := 2^(1425818826409217809901330090072395636042775758724408193878598949899840919979815757674827037121732976*n-I.gain+loss+7)) usable stable few off' (by
    refine (Nat.mul_le_mul_right _ ht).trans ?_
    rw [← pow_add,show 43980750137441719304197615694173917115275403164846166623083395963833562479678350936628681387366816*n+(1751094634902610286585738907025864166875238455229606102503090773530313116593873835672710794290146402*n-I.gain+7) = 1425818826409217809901330090072395636042775758724408193878598949899840919979815757674827037121732976*n-I.gain+7+369256558630834195988606432647642447947738099670044075247575219594305759093736428934512438555780242*n by omega,pow_add 2 _ (369256558630834195988606432647642447947738099670044075247575219594305759093736428934512438555780242*n)]
    refine (Nat.mul_le_mul_left _ bottom).trans_eq ?_
    rw [mul_comm (7^hdim),← mul_assoc,← pow_add,add_right_comm])
  let pass (i : Tag tdim) (y : Y n) := I.pass (srcIdx hc (F i)) (readY hc (F i) y)
  have hpass (i : Tag tdim) : card {y // pass i y} * 2^I.drop ≤ card (Y n) := by
    have hi := (Finite.injective_iff_surjective.mpr (readY_surj hc (F i)))
    have bound := (Phase.counted Phase.product_mass (U := 0) (V := 0) (cap := 0) (R := I.R)
      (srcIdx hc (F i)) I.src (fits (F i)).src.code rich.pos).2 (630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n-I.drop)
    rw [bits_card]
    refine (Nat.mul_le_mul_right _ ((Fintype.card_le_of_injective (fun y =>
      ⟨readY hc (F i) y.val,y.property⟩) ?_).trans bound)).trans_eq ?_
    · intro x y he; exact Subtype.ext (hi (congrArg Subtype.val he))
    · rw [← pow_add,Nat.sub_add_cancel rich.safe]
  have surj (z : Vec p c × Vec p u × Vec p l) :
      ∃ w : XX n tdim, R w = z ∧ ∀ v, ∃ y, K (w,y) = v ∧ pass (tag w) y ∧ usable (w,y) := by
    let t := cast.symm z
    let t' := g.symm t.2
    let i := lab t'.2
    obtain ⟨x,hx,hy⟩ := hxW t'.2 (t.1,t'.1)
    obtain ⟨v,hv⟩ := arrange_surj hc (F i) x
    refine ⟨Z.symm (i,v),?_,?_⟩
    · have hkw : kw i = t'.2 := lab.injective.extend_apply _ _ _
      change (tally T (rowIdx hc (F i)) x, tally (xW i) id x) = (t.1,t'.1) at hx
      simp only [R,Xr,tag,Equiv.apply_symm_apply,hv,hkw, (Prod.mk.inj hx).1, (Prod.mk.inj hx).2,
        Prod.mk.eta,t',t,AddEquiv.apply_symm_apply]
    · intro q
      obtain ⟨y,eqy,py,gy⟩ := hy (A (-q))
      obtain ⟨w,hw⟩ := readY_surj hc (F i) y
      refine ⟨w,?_⟩
      simp only [K,tag,pass,usable,good,Equiv.apply_symm_apply,hw,hv]
      exact ⟨(congrArg (fun a => -A.symm a) eqy).trans (by simp),py,gy⟩
  choose row hrow hyv using surj
  have onto (z : Point (Vec p c) (Vec p u × Vec p l)) : ∃ w : Cell n tdim,
      (((R w.1).1 - K w,(R w.1).2),K w) = z ∧ w.1 = row (R w.1) ∧ pass (tag w.1) w.2 ∧ usable w := by
    let r := row (z.1.1 + z.2,z.1.2)
    obtain ⟨y,hy,py,gy⟩ := hyv (z.1.1 + z.2,z.1.2) z.2
    refine ⟨(r,y),?_,?_,py,gy⟩ <;> simp only [r,hrow,hy,add_sub_cancel_right,Prod.mk.eta]
  choose W hW using onto
  choose idx label hidx using fun z => hr (W z) (hW z).2.2.2
  let B : Board7 p c u l n tdim hdim loss I.gain := {
    rotor := P
    R := R
    K := K
    sep := sep
    see := fun d w => Yr (next d (tag w.1)) (readY hc (F (next d (tag w.1))) w.2)
    seen := by intro d w; simp only [K,tag,hrun,view]
    unit := fun _ i y => Yr i (readY hc (F i) y)
    base := fun d w => Yr (tag w.1) (knownY hc (F (tag w.1)) (F (next d (tag w.1))) (L d) w.2)
    split := by
      intro d w
      exact yd (tag w.1) _ _ _ (partitionY hc (F (tag w.1)) (F (next d (tag w.1)))
        (L d) (Z w.1).2 w.2)
    rep := rep
    loc := fun z => (idx z,label z)
    read := by intro z; rw [hidx]; exact (hW z).1 }
  have price (d : Lab hdim) : (B.dual d).card ≤ D F d (L d) := by
    let S (i : Tag tdim) := arm hc (F i) (F (next d i)) (L d)
    have sub : B.dual d ⊆ Finset.univ.biUnion fun i => (S i).image (Prod.mk i) := by
      intro x hx
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_biUnion.mpr ⟨tag w.1,Finset.mem_univ _,Finset.mem_image.mpr
        ⟨_,Finset.mem_image.mpr ⟨w.2,Finset.mem_univ _,rfl⟩,rfl⟩⟩
    exact ((Finset.card_le_card sub).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun i _ => Finset.card_image_le)
  have key (w : Cell n tdim) : (A (B.pt w).1.1).1 =
      tally T (rowIdx hc (F (tag w.1))) (arrange hc (F (tag w.1)) (Z w.1).2) +
      tally T (srcIdx hc (F (tag w.1))) (readY hc (F (tag w.1)) w.2) := by
    change (A ((R w.1).1 - K w)).1 = _
    simp only [R,K,Yr,Xr,cast,AddEquiv.coe_mk,Equiv.coe_fn_mk,sub_neg_eq_add,map_add,
      AddEquiv.apply_symm_apply,Prod.fst_add]
  have locked (d : Lab hdim) (w : Cell n tdim) : (A (B.pt (P.run d w)).1.1).1 = (A (B.pt w).1.1).1 := by
    rw [key,key]
    simp only [tag,hrun]
    exact invariant hc (F (tag w.1)) (F (next d (tag w.1))) (L d) T (Z w.1).2 w.2
  obtain ⟨inst,thin⟩ := filterRoster hc E F Z L pass hpass B rfl (by
    intro u
    change pass (tag (P.run (label u) (rep (idx u))).1) (P.run (label u) (rep (idx u))).2
    rw [hidx]; exact (hW u).2.2.1)
  refine ⟨B,inst,row,thin,?_,?_,reps,area,(Finset.sum_le_sum fun d _ => price d).trans dual,
    (price 0).trans (by rw [map_zero]; exact (hz F).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))⟩
  · intro z
    change (P.run (label z) (rep (idx z))).1 = row (R (P.run (label z) (rep (idx z))).1)
    rw [hidx]; exact (hW z).2.1
  · intro u v he
    conv_lhs => rw [← B.pt_word u]
    conv_rhs => rw [← B.pt_word v]
    unfold Board.word
    rw [show B.rotor = P from rfl,locked,locked,he]

end Boost.Shell
