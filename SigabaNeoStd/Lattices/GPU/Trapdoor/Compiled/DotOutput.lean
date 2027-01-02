import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DotInput
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.PairStores

/-! # Leader and non-leader exits of the plane dot product -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

variable {s : Shape} {src dst : ℕ} {heap : List Alloc} {t : Lanes s}

def address (s : Shape) (dst c : ℕ) :=
  let i := ((s.tiles*layer s c)%2^64+tile s c)%2^64
  let off := (i+(s.stride*s.n)%2^64)%2^64
  ((off <<< 4)%2^64+dst)%2^64

theorem address_eq (h : s.Valid) (placed : Placed heap) (out : Buffer s dst heap)
    (c : Fin (count s)) : address s dst c = dst+16*(s.stride*s.n+c.val) := by
  have lt := out.bounds placed (show c.val < planes*s.tiles by rw [← count_eq]; exact c.isLt)
  simp only [address,Nat.shiftLeft_eq,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod,number h c]
  rw [show (c.val+s.stride*s.n)*2^4+dst = dst+16*(s.stride*s.n+c.val) by ring]
  exact Nat.mod_eq_of_lt (by omega)

def last (s : Shape) (dst c k : ℕ) (z : ℤ) :=
  point 252 [(190,lo z),(191,hi z),(11,k),(6,dst),(8,tile s c),(14,262160),(32,layer s c)]

theorem wires (h : s.Valid) (hd : dst < 2^64) (t : Lanes s) (z : ℤ) :
    point ports.input.pc (unpackRegs
      (Sum.regs ports.early ports.input t.2.val z (keep s dst t.1))) = data s dst t.1 t.2 z ∧
    point ports.result.pc (unpackRegs
      (Sum.regs ports ports.result t.2.val z (keep s dst t.1))) = last s dst t.1 t.2 z := by
  have hk := toNat_ofNat_lt (show t.2.val < 2^64 by omega)
  have hd := toNat_ofNat_lt hd
  have ht := toNat_ofNat_lt (show tile s t.1 < 2^64 by have := tile_lt h t.1; have := h.tiles_range; omega)
  have hp := toNat_ofNat_lt (show layer s t.1 < 2^64 from (layer_lt s t.1).trans (by decide))
  simp only [ports,pair,Ports.early,Sum.regs,keep,pins,unpackRegs,List.map_cons,List.map_nil,
    word_lo,word_hi,hk,hd,ht,hp]
  exact ⟨rfl,rfl⟩

theorem done (h : s.Valid) (placed : Placed heap) (out : Buffer s dst heap)
    (adm : (call s src dst heap).Admits dot_kernel)
    (a : Args s src dst ((prog s src dst heap).env t) (prog s src dst heap).init)
    (v : ℕ → ℕ → ℤ) {r : Thread} {z : ℤ}
    (live : Scalar.Live r (last s dst t.1 t.2 z))
    (value : t.2.val = 0 → z = Reduction.block (v t.1)) :
    let P := prog s src dst heap
    let E := partials s v
    let m := install (count s) v P.init
    Retired P t (leader (fun l => input s l ∨ Out E t.1 l) t) (leader (Out E t.1) t) m r
      (if t.2.val = 0 then Word.patch m (E t.1) else m) := by
  let P := prog s src dst heap
  let M := install (count s) v P.init
  let E := partials s v
  have test := follower t.2.isLt
  by_cases lead : t.2.val = 0
  · simp only [leader,lead,ite_true]
    have g := test.trans (decide_eq_false (not_not.mpr lead))
    let R := fun l => input s l ∨ Out E t.1 l
    have par : ∀ l, Word.Param l → R l := fun _ h => .inl (.inl h)
    have st := stores (M:=M) (W:=Out E t.1) placed out adm ordinary rfl t.1 t.2
      (show t.1.val < planes*s.tiles by rw [← count_eq]; exact t.1.isLt)
      (Reduction.block (v t.1)) (fun _ h => h) (address_eq h placed out t.1)
    rw [value lead] at live
    refine retire (C:=dot_kernel.body)
      (path:=.block 1 [] (.branch false (.block 11 [.load s.n,.load s.stride,.load s.tiles,
        .store (bottom s t.1 (Reduction.block (v t.1)) M),.store (Word.patch M (E t.1))] .exit)))
      live rfl ?_
    exact path%[1,congrArg some g,installed_load a.n par,installed_load a.stride par,1,
      installed_load a.tiles par,5,st.1,st.2,rfl,rfl,rfl]
  · simp only [leader,ite_eq_right lead]
    refine retire (C:=dot_kernel.body) (path:=.block 1 [] (.branch true .exit)) live rfl ?_
    exact path%[1,congrArg some (test.trans (decide_eq_true lead)),rfl,rfl,rfl]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot
