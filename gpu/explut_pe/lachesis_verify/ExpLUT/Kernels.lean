import ExpLUT.Machine
import ExpLUT.Decode

namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

def shoupBody : Code := kernel% "../ptx/core.ptx" "shoup_mul"
def difBody : Code := kernel% "../ptx/core.ptx" "dif"
def ditBody : Code := kernel% "../ptx/core.ptx" "dit"
def dcBody : Code := kernel% "../ptx/core.ptx" "dc_step"
def autBody : Code := kernel% "../ptx/core.ptx" "aut"
def addBody : Code := kernel% "../ptx/probes.ptx" "limb_add"
def subBody : Code := kernel% "../ptx/probes.ptx" "limb_sub"
def mulBody : Code := kernel% "../ptx/probes.ptx" "limb_mul"
def rootBody : Code := kernel% "../ptx/probes.ptx" "root_step"

def params (args : List Nat) : List Access :=
  args.zipIdx.map fun (v,i) => .read (.sp .param) 8 (2^18 * (i+1)) v

def address (p : Nat) (off : Int) := ofInt 64 (p + off)
def output (p y : Nat) : Access := .write (address p 0) (y % B)
def second (p y : Nat) : Access := .write (address p 8) (y % B)
def lo (x y : Nat) := AluOp.apply (.mulLo 64) [x,y]
def hi (x y : Nat) := AluOp.apply (.mulHi 64 false) [x,y]
def add (x y : Nat) := AluOp.apply (.add 64) [x,y]
def sub (x y : Nat) := AluOp.apply (.sub 64) [x,y]
def sel (x y p : Nat) := AluOp.apply .selp [x,y,p]
def lt (x y : Nat) := AluOp.apply (.setp .lt 64 false) [x,y]
def red (x q : Nat) := sub x (sel 0 q (lt x q))
def shoup (x w pre q : Nat) := red (sub (lo x w) (lo (hi x pre) q)) q
def diff (x y q : Nat) := red (sub (add x q) y) q
def sum (x y q : Nat) := red (add y x) q
def trial (x r t : Nat) := sel r t (AluOp.apply (.setp .gt 64 false) [lo t t,x])

macro "replay" : tactic => `(tactic| (
  apply refineCert
  intro e
  repeat first
    | exact Cert.stop rfl
    | refine Cert.load rfl ?_
    | refine Cert.alu _ rfl rfl rfl ?_
    | refine Cert.store _ rfl rfl ?_))

theorem root_trace (p x r t : Nat) :
    Refines rootBody (params [p,x,r,t] ++ [output p (trial x r t)]) := by
  replay

#print axioms root_trace

theorem shoup_trace (p x w pre q : Nat) : Refines shoupBody
    (params [p,x,w,pre,q] ++ [output p (shoup x w pre q)]) := by
  replay

theorem dif_trace (p x y w pre q : Nat) : Refines difBody
    (params [p,x,y,w,pre,q] ++ [output p (sum x y q), second p (shoup (diff x y q) w pre q)]) := by
  replay

theorem dit_trace (p x y w pre q : Nat) : Refines ditBody
    (params [p,x,y,w,pre,q] ++
      [output p (sum x (shoup y w pre q) q), second p (diff x (shoup y w pre q) q)]) := by
  replay

def rem64 (x q : Nat) := AluOp.apply (.rem 64 false) [x,q]
def shr (x i : Nat) := AluOp.apply (.shr 64 false) [x,i]
def shl (x i : Nat) := AluOp.apply (.shl 64) [x,i]
def dcInput (x r d q : Nat) :=
  red (add (diff x (rem64 r q) q) (sel (rem64 d q) 0 (lt (shr d 1) r))) q

theorem dc_trace (p x r d q w pre : Nat) (hq : q % B ≠ 0) : Refines dcBody
    (params [p,x,r,d,q,w,pre] ++ [output p (shoup (dcInput x r d q) w pre q)]) := by
  replay
  refine Cert.alu [r,q] rfl rfl (by simp [AluOp.unspec, B] at *; assumption) ?_
  refine Cert.alu [d,q] rfl rfl (by simp [AluOp.unspec, B] at *; assumption) ?_
  repeat first
    | exact Cert.stop rfl
    | refine Cert.alu _ rfl rfl rfl ?_
    | refine Cert.store _ rfl rfl ?_

def bitrev (x bits : Nat) :=
  shr (AluOp.apply (.brev 64) [x]) (AluOp.apply (.sub 32) [64,bits])
def slot (s k bits : Nat) :=
  bitrev (shr (lo (AluOp.apply (.or 64) [shl (bitrev s bits) 1,1]) k) 1) bits
def atSlot (base i : Nat) := address (add base (shl i 3)) 0
def autParams (p a s k bits : Nat) := params [p,a,s,k] ++
  [Access.read (.sp .param) 4 (2^18*5) bits]

theorem aut_trace (p a s k bits v : Nat) : Refines autBody
    (autParams p a s k bits ++ [.read (.sp .global) 8 (atSlot a (slot s k bits)) v,
      .write (atSlot p s) (v % B)]) := by
  replay

def carry (x y : Nat) := sel 1 0 (lt (add x y) x)
def addH (a b c d : Nat) := add (add c a) (carry d b)
def subH (a b c d : Nat) := add (sub a c) (sel (B-1) 0 (lt b d))
def mid (a b d : Nat) := add (hi b d) (lo d a)
def mulH (a b c d : Nat) :=
  add (add (add (add (hi a d) (lo c a)) (hi b c))
    (carry (hi b d) (lo d a))) (carry (mid a b d) (lo c b))
def mulL (a b c d : Nat) := add (mid a b d) (lo c b)

theorem add_trace (p a b c d : Nat) : Refines addBody
    (params [p,a,b,c,d] ++ [output p (addH a b c d), second p (add d b)]) := by
  replay

theorem sub_trace (p a b c d : Nat) : Refines subBody
    (params [p,a,b,c,d] ++ [output p (subH a b c d), second p (sub b d)]) := by
  replay

theorem mul_trace (p a b c d : Nat) : Refines mulBody
    (params [p,a,b,c,d] ++ [output p (mulH a b c d), second p (mulL a b c d)]) := by
  replay

#print axioms shoup_trace
#print axioms dif_trace
#print axioms dit_trace
#print axioms dc_trace
#print axioms aut_trace
#print axioms add_trace
#print axioms sub_trace
#print axioms mul_trace
end ExpLUT
