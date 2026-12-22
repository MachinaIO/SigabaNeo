import ExpLUT.InitRingDigit
import ExpLUT.InitRingFormula

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

structure Basis where
  table : Tables
  weight : Nat → Nat → Nat

def Basis.ops (a : Basis) (w : Words) : Extra Nat where
  ring := a.table.modular
  source b u := layer 0 fun t j => w b (u + Layout.index t j) % B
  extract d k t x := Codegen.balancedResidue (a.table.q d) k (a.table.q t) x
  weight d t x := x*a.weight d t%a.table.q t
  repack x := x
  move _ s i t x := if i+s < 16 ∨ x = 0 then x else a.table.q t-x

def sideBit (p : Args) (a : Nat) := if a = 0 then p.x else p.y

/-- The only data checks are on the input cells and static multiplier table. -/
def Expr.Ready (a : Basis) (w : Words) (e : Env) (l : Nat) : Nat → Expr → Prop
  | _,.zero => True
  | n,.load b u => ∀ t < n, ∀ j < 16, w b (u+Layout.index t j)%B < a.table.q t
  | n,.repack x => Ready a w e l n x
  | n,.add x y | n,.sub x y | n,.mul x y => Ready a w e l n x ∧ Ready a w e l n y
  | n,.aut _ x => Ready a w e l n x
  | _,.digit d x => d < 3*l ∧ Ready a w e l l x
  | n,.project d x => n ≤ l ∧ Ready a w e l (2*l) x ∧
    ∀ t < 2*l, PairAt w (Layout.weight l d t) (a.weight d t) (a.table.q t)
  | n,.move side shift x => side < 2 ∧ shift = 2*(sideBit e.p side).toNat ∧
      e.z.reg 4 = e.p.x.toNat ∧ e.z.reg 5 = e.p.y.toNat ∧ Ready a w e l n x
  | _,.pad x => Ready a w e l l x

structure Initial (a : Basis) (e : Env) (l : Nat) : Prop extends Encoded l e.z.words a.table where
  low : ∀ t < l, 512 < a.table.q t

def Compatible (a : Basis) (e : Env) (l n : Nat) (x : Expr) :=
  PolyAgree (Matches e a.table) n (x.eval (Codegen.extra l) l n)
    (x.eval (a.ops e.z.words) l n)

theorem slot_lt (i k : Nat) : sourceSlot i 16 k < 16 := by
  unfold sourceSlot
  rw [show Nat.log 2 16 = 4 by decide]
  generalize (2*reverseLoop 4 i 0+1)*k%(2*16)/2 = j
  simp only [reverseLoop];omega

namespace Codegen
def gate (x y side i : Nat) :=
  let r := if side = 0 then 0 else AluOp.apply (.add 32) [0,1]
  let a := ExpLUT.sel x y (AluOp.apply (.setp .eq 32 true) [r,0])
  let j := AluOp.apply (.add 32) [AluOp.apply (.shl 32) [a,1],i]
  let mask := if i = 0 then AluOp.apply (.and 32) [a,8] else AluOp.apply (.and 32) [j,16]
  AluOp.apply (.setp .eq 32 true) [mask,0]

theorem gate_ok {e : Env} {side i : Nat}
    (hx : e.z.reg 4 = e.p.x.toNat) (hy : e.z.reg 5 = e.p.y.toNat)
    (hs : side < 2) (hi : i < 16) :
    T.val e (nonwrap side i) = if i+2*(sideBit e.p side).toNat < 16 then 1 else 0 := by
  have calcGate : T.val e (nonwrap side i) = gate (e.z.reg 4) (e.z.reg 5) side i := by
    unfold nonwrap gate;split <;> split <;> rfl
  rw [calcGate,hx,hy]
  have grid : ∀ (x y : Bool) (s : Fin 2) (j : Fin 16),
      gate x.toNat y.toNat s j = if j.val + 2*(if s.val = 0 then x else y).toNat < 16
        then 1 else 0 := by decide +kernel
  exact grid e.p.x e.p.y ⟨side,hs⟩ ⟨i,hi⟩

theorem signed_move (x m : Nat) (wrap : Prop) [Decidable wrap] (hx : x < m) (hm : m < 2^31) :
    ExpLUT.sel x (sub m x) (AluOp.apply (.or 1)
      [if wrap then 1 else 0, AluOp.apply (.setp .eq 64 true) [x,0]]) =
      if wrap ∨ x = 0 then x else m-x := by
  rw [ExpLUT.minus]
  by_cases h : x = 0
  · subst x;split <;> simp [ExpLUT.sel,AluOp.apply,Cmp.test,Cmp.on,toInt]
  have flag : AluOp.apply (.setp .eq 64 true) [x,0] = 0 := by
    simp [AluOp.apply,Cmp.on,Cmp.test,toInt];split_ifs <;> omega
  rw [flag]
  by_cases w : wrap <;> simp [ExpLUT.sel,AluOp.apply,w,h,B]
  omega

end Codegen
end ExpLUT.InitPTX.Ring
