/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Paint.Tariff
import Submission.Shell.Oracle

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Paint
open Joint Offset Tensor Shell Turn Pocket Strip RowsOf
open Mid (Bits)

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2400000

variable {G E U C I O : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup U]
  [Fintype G] [Fintype E] [Fintype U] [Fintype C] [AddCommGroup O] [Fintype O]
  {f d h t o J b p a l m c k r T v W Ω cost price : ℕ} [Fact p.Prime]

private theorem fast_query {n s : I → ℕ} {env : I → Val}
    {D : ∀ i, Jobs G E (U × C) (s i)} {V : ∀ i, Tint G E U (s i)}
    (hs : Short n s) (fs : FastN n env s) (hd : JobsOK n env D) (hv : TintOK n s env V)
    {Y : Type} (u : Y → I) {e : Y → Val} (q : ∀ j, Trip G E (s (u j)))
    (back : Fast (n ∘ u) e (env ∘ u)) (fq : FastV (n ∘ u) e q) :
    FastV (n ∘ u) e (fun j => trip (xAt (q j)) (yAt (q j)) (join (τAt (q j))
      (ask (D (u j)) (V (u j)) (xAt (q j) + yAt (q j)) (τAt (q j))))) := by
  have ss := hs.comp u
  have fp : FastN (n ∘ u) e (s ∘ u) := pullFast u back fs
  have fx := FastV.map ss fp fq (fun z => z.1.1)
  have fy := FastV.map ss fp fq Prod.snd
  have ft := FastV.map ss fp fq (fun z => z.1.2)
  have fz := FastV.add ss fp fx fy
  have tag := (hd.ok u _ back ft).tag id _ Can.id fz
  have fl := hv.lin u _ back (FastV.zip ss fp fz ft Prod.mk)
  have fb : FastV (n ∘ u) e (s := s ∘ u) (fun j => (V (u j)).bias) := pullFast u back hv.bias
  have fa := FastV.add ss fp (FastV.map ss fp tag Prod.fst) (FastV.add ss fp fl fb)
  exact FastV.zip ss fp fq fa (fun z a => ((z.1.1,(z.1.2,a)),z.2))

theorem solve {bodyBits labelBits free drop : ℕ} (B : Board G (E × Vec p l) f d h t o) [Roster B]
    (K : G × E × Vec p l → RBits f d) (can : Canonical B K) (thin : Thins B drop)
    (hdro : drop ≤ bodyBits-v*b) (F : Album O B.rotor) (L : Flag h J) (A : (G × E) ≃+ Vec p a)
    (Q : Point G (E × Vec p l) ≃+ Vec p m)
    (hT : 0 < T) (hw : 7^h*(J+1)^2 ≤ T) (hm : (J+1)^k*r ≤ T^k)
    (hl : R J * 2^(free+labelBits-v*b)*(card G*card E) ≤ T)
    (hr : R J * 2^(bodyBits-v*b) ≤ T)
    (tar : Tariff p l c (R J * 2^(bodyBits-v*b)) (R J * 2^(bodyBits-v*b-drop))
      (R J * 2^(labelBits-v*b)*(card (Body f d) / 2^drop * card E))
      (card E) T W Ω) (hwpos : 0 < W)
    (hx : addition (G × G × E × Vec p l) cost) (hcost : card (G × G × E × Vec p l) ≤ cost)
    (ho : addition (O × Septs h) price) (hprice : card (O × Septs h) ≤ price)
    (tc : cost ≤ T) (tp : price ≤ T) (tb : card (Body f d) ≤ T)
    (sizes : ∀ s : ℕ, (∑ x : Off L b s, ∏ j, B.rotor.area (x.val j)) ≤
          (R J * 2^(bodyBits-v*b))^s ∧
        (∑ x : Off L b s, ∏ j, (B.dual (x.val j)).card) ≤ (R J * 2^(free+labelBits-v*b))^s ∧
        card (Off L b s) ≤ (R J * 2^(labelBits-v*b))^s)
    (dense : Many B L b k r (Vec p c)) : LargeOracle G E (Vec p l × Vec p c) k (T^k) := by
  intro I n s e D hs fs hd
  let len i := k*s i
  let time i := T^len i
  have ss : Short n len := hs.mul k
  have ff : FastN n e len := (FastN.const k).mul fs
  obtain ⟨w,cw,bw,H⟩ := weights L b ss ff
  have cw' : Can n e time w := cw.le fun i => Nat.pow_le_pow_left hw _
  have fw : FastN n w len := Fast.comp bw ff
  have dj : JobsOK n w D := hd.pull id bw
  have hh : ∀ i, (7^h)^len i ≤ time i := fun i => Nat.pow_le_pow_left
    ((Nat.le_mul_of_pos_right _ (show 0 < (J+1)^2 by positivity)).trans hw) _
  have hg : ∀ i, card (Keys B L b (len i)) ≤ (R J * 2^(bodyBits-v*b))^len i := by
    intro i
    rw [keys_count]
    exact (sizes (len i)).1
  have hf := fun i => tests_count B K L b thin (sizes (len i)).2.2
  have hfiltered := fun i => singles_count B L b thin hdro (sizes (len i)).1
  have hy := RowsOf.side ss fw H B.rotor.compat hh
    (fun i => (sizes (len i)).1.trans (Nat.pow_le_pow_left hr _))
  obtain ⟨M,cm,hM⟩ := sweep B K A D ss fw dj F H hT W hx hcost ho hprice tc tp tb hg hf hy
  let V := fun i => encoded A (M i)
  let z := fun i => (w i).pair (matrix (M i))
  have back : Fast n z w := Can.fst ..
  have fz : FastN n z len := Fast.comp back fw
  have dz : JobsOK n z D := dj.pull id back
  have hz : WeightsOK L b n len z := Weights H id back
  have vz : TintOK n len z V := encoded_ok A ss fz (Can.snd ..)
  have sz := fun i => selected_size B K L b A (D i) tar hwpos (hf i) (hfiltered i) (M i) (hM i)
  obtain ⟨N,cn,hN⟩ := visit B K Q D V ss fz hz dz vz (T := time) (fun _ => pow_pos hT _) hh
    (fun i => (Nat.mul_le_mul_right _ (sizes (len i)).2.1).trans (by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hl _))
    (hy.change back) (fun i => (sz i).2) (fun i => (sz i).1)
  let env := fun i => (z i).pair (matrix (N i))
  have prev : Fast n env z := Can.fst ..
  have fe : FastN n env len := Fast.comp prev fz
  have de : JobsOK n env D := dz.pull id prev
  have he : WeightsOK L b n len env := Weights hz id prev
  have ve : TintOK n len env V := encoded_ok A ss fe (Fast.snd prev)
  obtain ⟨y,cy,byenv,ry⟩ := gather B K Q D V ss fe he de ve can N hN
  have fj := film_ok ss fe de ve
  obtain ⟨x,cx,rx⟩ := dense (fun i => film (D i) (V i)) (fun i => shear Q (N i)) hs
    (Fast.comp prev (Fast.comp back (Fast.comp bw fs))) fj (fast_shift Q ss fz N) he
  have cx' : Can n env time x := cx.le fun i => by
    unfold time len; rw [pow_mul]; exact Nat.pow_le_pow_left hm _
  refine ⟨_, (serial cw' (serial (keep cm) (serial (keep cn) (parallel cx' cy)))).le
    (fun i => by unfold time len; rw [pow_mul]), ?_⟩
  intro Y u qenv q access fq
  have fquery := fast_query ss fe de ve u q (pullFast u access.snd byenv) fq
  apply (FastZ.sub (rx u _ access.fst fquery) (ry u _ access.snd fquery (fun _ => rfl))).congr
  intro j
  exact congrArg Val.num ((Shell.recover fj (u j) B (shear Q (N (u j))) L b
    (xAt (q j)) (yAt (q j)) (join (τAt (q j))
      (ask (D (u j)) (V (u j)) (xAt (q j) + yAt (q j)) (τAt (q j))))).trans
    (film_count hd V (u j) (xAt (q j)) (yAt (q j)) (τAt (q j))))

end Boost.Paint
