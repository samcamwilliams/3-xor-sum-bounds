/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Shell.Plans

noncomputable section
open scoped Classical
open Fintype (card)
namespace Boost.Shell.RowsOf
open Joint Offset Tensor Turn Pocket
open Mid (Bits)

abbrev Left (G E : Type) (t f : ℕ) := (Septs t × Bits f) × G × E
abbrev Right (E : Type) (f d : ℕ) := Body f d × E

variable {G E : Type} [AddCommGroup G] [AddCommGroup E]
  {f d h t o J s b : ℕ} (B : Board G E f d h t o)

def lk (y : Left G E t f) := (y.1.1,y.2)

def rk (a : Septs h) (z : Right E f d) :=
  (B.sep.tag z.1.1,(B.sep.base a z.1).1 - B.see a z.1, (B.sep.base a z.1).2 + z.2)

def unit (a : Septs h) (y : Left G E t f) := B.sep.unit a y.1.1 y.1.2

def lhs (a : Septs h) (y : Left G E t f) := unit B a y + y.2

def ld (a : Septs h) (y : Left G E t f) : Point G E :=
  let v := B.unit a y.1.1 y.1.2
  ((-v - (unit B a y).1,-(unit B a y).2),v)

def rd (a : Septs h) (z : Right E f d) : Point G E :=
  let r := B.R z.1.1
  let v := B.base a z.1
  (((B.sep.base a z.1).1 - B.see a z.1 - r.1 + v, (B.sep.base a z.1).2 - r.2), B.see a z.1 - v)

def sendR (a : Septs h) (w : Body f d) (u : E) : Right E f d := (view B.rotor a w,u)

def sendL (a : Septs h) (w : Body f d) (u : E) : Left G E t f :=
  ((B.sep.tag w.1,B.sep.mask a w),(rk B a (sendR B a w u)).2)

theorem access (a : Septs h) (w : Body f d) (u : E) :
    lhs B a (sendL B a w u) = ((B.pt (B.rotor.run a w)).1.1,(B.pt (B.rotor.run a w)).1.2 + u) := by
  simp only [lhs,unit,sendL,rk,sendR,Board.pt,B.seen,B.sep.split,
    Prod.fst_add,Prod.snd_add,add_sub_assoc,add_assoc]
  rfl

theorem delta (a : Septs h) (w : Body f d) (u : E) :
    ld B a (sendL B a w u) - rd B a (sendR B a w u) = B.pt w - B.pt (B.rotor.run a w) := by
  simp only [ld,rd,unit,sendL,sendR,Board.pt,B.seen,B.sep.split]
  rw [B.split a w]
  change ((_,_),_) - (((_ - _ - (B.R w.1).1 + _, _ - (B.R w.1).2)),_) = _
  ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] <;> abel

variable {V : Type} [Fintype V]

abbrev Side (L : Flag h J) (b s : ℕ) (U : Septs h → Finset V) :=
  Σ a : Off L b s, {v : Wrd V s // ∀ j, v j ∈ U (a.val j)}

def vals {L : Flag h J} {U : Septs h → Finset V} (x : Side L b s U) :=
  Val.pair (vec x.1.val) (vec x.2.val)

variable [Fintype G] [Fintype E] (L : Flag h J) (b s : ℕ)

def ls (a : Septs h) := B.dual a ×ˢ (Finset.univ : Finset (G × E))
def rs (a : Septs h) := B.rotor.compat a ×ˢ (Finset.univ : Finset E)

abbrev Y := Side L b s (ls B)
abbrev Z := Side L b s (rs B)
abbrev X (E : Type) (f d : ℕ) := Off L b s × Wrd (Body f d) s × Wrd E s

variable {L b s}

def xl (x : X L b s E f d) : Y B L b s :=
  ⟨x.1,fun j => sendL B (x.1.val j) (x.2.1 j) (x.2.2 j),fun j =>
    Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x.2.1 j,Finset.mem_univ _,rfl⟩,Finset.mem_univ _⟩⟩

def xr (x : X L b s E f d) : Z B L b s :=
  ⟨x.1,fun j => sendR B (x.1.val j) (x.2.1 j) (x.2.2 j),fun j =>
    Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x.2.1 j,Finset.mem_univ _,rfl⟩,Finset.mem_univ _⟩⟩

def kl (y : Y B L b s) := Radix.code fun j => (y.1.val j,lk (y.2.val j))
def kr (z : Z B L b s) := Radix.code fun j => (z.1.val j,rk B (z.1.val j) (z.2.val j))

def unpack (a : Septs h) (y : Left G E t f) (z : Right E f d) :=
  Function.invFun (fun w => (B.sep.mask a w,view B.rotor a w)) (y.1.2,z.1)

theorem unpack_id (a : Septs h) (w : Body f d) (u : E) :
    unpack B a (sendL B a w u) (sendR B a w u) = w := by
  have hi : Function.Injective (fun w => (B.sep.mask a w,view B.rotor a w)) := by
    intro w v hv; exact B.sep.inj a w v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  exact Function.leftInverse_invFun hi w

theorem inj (x x' : X L b s E f d) (hl : xl B x = xl B x') (hr : xr B x = xr B x') : x = x' := by
  let get (y : Y B L b s) (z : Z B L b s) : X L b s E f d :=
    (y.1,fun j => unpack B (y.1.val j) (y.2.val j) (z.2.val j),fun j => (z.2.val j).2)
  have h (u : X L b s E f d) : get (xl B u) (xr B u) = u := by
    simp only [get,xl,xr,unpack_id]; rfl
  exact (h x).symm.trans (by rw [hl,hr,h])

theorem glue (y : Y B L b s) (z : Z B L b s) (hkey : kl B y = kr B z) :
    ∃ x, xl B x = y ∧ xr B x = z := by
  obtain ⟨a,y,hy⟩ := y
  obtain ⟨a',z,hz⟩ := z
  have eq := Radix.code_injective hkey
  have ha : a = a' := Subtype.ext (funext fun j => congrArg Prod.fst (congrFun eq j))
  subst a'
  have hk (j : Fin s) : lk (y j) = rk B (a.val j) (z j) := congrArg Prod.snd (congrFun eq j)
  have rel (j : Fin s) : ∃ w, sendL B (a.val j) w (z j).2 = y j ∧ sendR B (a.val j) w (z j).2 = z j := by
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp (Finset.mem_product.mp (hy j)).1
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp (Finset.mem_product.mp (hz j)).1
    change view B.rotor (a.val j) v = (z j).1 at hv
    have h₁ : B.sep.tag u.1 = B.sep.tag v.1 := by
      calc
        _ = (y j).1.1 := congrArg Prod.fst hu
        _ = B.sep.tag (z j).1.1 := congrArg Prod.fst (hk j)
        _ = _ := by rw [←hv]; rfl
    obtain ⟨w,hw,hv'⟩ := B.sep.glue (a.val j) u v h₁
    have hg := hv'.trans hv
    have hr : sendR B (a.val j) w (z j).2 = z j := Prod.ext hg rfl
    refine ⟨w,?_,hr⟩
    unfold sendL
    rw [hr,← hk j]
    refine Prod.ext (Prod.ext ?_ (hw.trans (congrArg Prod.snd hu))) rfl
    have hh := congrArg (fun q : Body f d => B.sep.tag q.1) hg
    exact hh.trans (congrArg Prod.fst (hk j)).symm
  choose w hw using rel
  exact ⟨(a,w,fun j => (z j).2),congrArg (Sigma.mk a) (Subtype.ext (funext fun j => (hw j).1)),
    congrArg (Sigma.mk a) (Subtype.ext (funext fun j => (hw j).2))⟩

end Boost.Shell.RowsOf
