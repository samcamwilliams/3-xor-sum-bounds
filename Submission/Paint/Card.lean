/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Paint.Right

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Paint
open Joint Offset Tensor Shell Turn Pocket Strip RowsOf
open Mid (Bits)

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2000000

variable {G E C : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup C]
  [Fintype G] [Fintype E] [Fintype C]
  {p a l c f d h t o J b s : ℕ} [Fact p.Prime] (L : Flag h J) (b : ℕ)
  (B : Board G (E × Vec p l) f d h t o) (K : G × E × Vec p l → RBits f d)
  (A : (G × E) ≃+ Vec p a) (D : Jobs G E (Vec p l × C) s) (M : Rows p (l*s) (a*s+1))

theorem pushed (x : Wrd (G × E) s) (y : Wrd (Vec p l) s) :
    push M (addr A x) = front (l*s) (Packing.unpack y) ↔
      y = (encoded A M).atPt (fst x) (snd x) := by
  have he (z : Vec p (l*s)) : front (l*s) z = z := by funext i; simp [front,i.isLt]
  have he' : join (fst x) (snd x) = x := rfl
  rw [he,← Bridge.pack_inj.eq_iff,Packing.pack_unpack,Tint.atPt,he']
  change _ ↔ y = Bridge.pack (push M (addr A x - addr A 0)) + Bridge.pack (push M (addr A 0))
  rw [BasisSearch.push_sub,show ∀ v w : Vec p (l*s), Bridge.pack (v-w) = Bridge.pack v - Bridge.pack w
    from fun _ _ => rfl,sub_add_cancel]
  exact eq_comm

theorem select_iff (w : Wrd (Body f d) s) :
    selected D (encoded A M) B K w ↔
      (∀ i, okRow B K (w i).1) ∧ accept A D M (arrival B w) := by
  unfold selected accept
  rw [pushed,req,sub_eq_iff_eq_add,add_comm ((encoded A M).atPt _ _)]
  rfl

theorem donor_iff (x : Tests B K L b s) :
    push M (addr A (site (arrival B (after B K x)))) = front (l*s) (Packing.unpack (bill D B (after B K x) x.2.2)) ↔
    let v := arrival B (after B K x)
    let y := B.K ∘ after B K x
    snd (snd v) + blue D (encoded A M) y x.2.2 = red D (encoded A M) (fst v - y) (fst (snd v) + x.2.2) := by
  rw [pushed]
  let v := arrival B (after B K x)
  let y := B.K ∘ after B K x
  have add : site v = join (fst v-y) (fst (snd v)+x.2.2) + join y (-x.2.2) := by
    funext i
    simp [site,join,fst,snd]
  change snd (snd v) - _ = (encoded A M).atPt (fst (site v)) (snd (site v)) ↔ _
  have ht : (encoded A M).atPt (fst (site v)) (snd (site v)) =
      (encoded A M).lin (join (fst v-y) (fst (snd v)+x.2.2)) + (encoded A M).atPt y (-x.2.2) := by
    change (encoded A M).lin (site v) + _ = _
    rw [add,map_add,add_assoc]; rfl
  rw [ht]
  dsimp only [red,blue]
  constructor <;> intro e <;> linear_combination (norm := abel) e

variable [Roster B]

theorem card_eligible :
    card {x : X L b s (E × Vec p l) f d // eligible B K D (encoded A M) x} ≤
    (contest B K L b A D).pairs M := by
  let H := {x : X L b s (E × Vec p l) f d // eligible B K D (encoded A M) x}
  let T := encoded A M
  have ok (x : H) := (activeR_iff B K D T x.val).mp x.property.2
  let pack (x : H) : Tests B K L b s := (x.val.1,⟨x.val.2.1,(ok x).1.1.1⟩,fst x.val.2.2)
  let trial (x : H) : Trials B K L b s := ⟨pack x,(ok x).1.2⟩
  have good (x : H) : (contest B K L b A D).valid M (trial x) := by
    refine ⟨((select_iff B K A D M x.val.2.1).mp (ok x).1.1).2,(donor_iff L b B K A D M (pack x)).mpr ?_⟩
    have hl := (activeL_iff B D T x.val).mp x.property.1
    have hr := (ok x).2
    have hz : xAt (donor B x.val) = fst (arrival B (after B K (pack x))) - B.K ∘ after B K (pack x) := rfl
    rw [hz] at hl
    dsimp only
    change _ + blue D T (yAt (donor B x.val)) (fst x.val.2.2) = _
    rw [←hr]; exact hl
  have hi : Function.Injective pack := by
    intro x y hxy
    have ha : x.val.1 = y.val.1 := congrArg (fun z : Tests B K L b s => z.1) hxy
    have hw : x.val.2.1 = y.val.2.1 := congrArg (fun z : Tests B K L b s => z.2.1.val) hxy
    have he : fst x.val.2.2 = fst y.val.2.2 := congrArg (fun z : Tests B K L b s => z.2.2) hxy
    have hn : donor B x.val = donor B y.val := by unfold donor; rw [ha,hw]
    have hv := (ok x).2
    rw [hn,he,← (ok y).2] at hv
    exact Subtype.ext (Prod.ext ha (Prod.ext hw (funext fun i => Prod.ext (congrFun he i) (congrFun hv i))))
  exact Fintype.card_le_of_injective (fun x : H => (⟨trial x,good x⟩ : {z // (contest B K L b A D).valid M z}))
    (fun _ _ eq => hi (congrArg (fun z => z.val.val) eq))

theorem card_solo :
    card {z : Keys B L b s // okKey B K D (encoded A M) z} ≤ (contest B K L b A D).singles M := by
  rw [Contest.singles,assess,Finset.sum_boole,Nat.cast_id,← Fintype.card_subtype]
  refine Fintype.card_le_of_injective (fun z => ⟨⟨z.val,z.property.2⟩,
    ((select_iff B K A D M _).mp z.property.1).2⟩) ?_
  exact fun _ _ eq => Subtype.ext (congrArg (fun z => z.val.val) eq)

end Boost.Paint
