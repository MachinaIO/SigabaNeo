import SigabaNeoStd.GPU.PTX.Coop.Link
import SigabaNeoStd.Lattices.GPU.Run.Switching.Heap

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! Register invariants at the four grid rendezvous. The two entries
allocate different register numbers. All stored addresses here are
derived from the ABI layout and the actual launch coordinates. -/

open Coop
variable {m : Mode} (p : Param m) (L : Layout m) (t : GridId p)

def quad (add : Bool) : Fin (Mode.down add).inputs := ⟨2,by simp [Mode.inputs]⟩

def tabPtr (L : Layout m) (j : ℕ) := address (u (L.inAddrs m.tab)) (49168*j)

def statusRegs : SymRegs := (7,u L.statusAddr)::initialRegs p t

def common : SymRegs :=
  let commonA := (8,u L.scratchAddr)::statusRegs p L t
  let src := u (L.inAddrs m.src)
  let table := u (L.inAddrs m.tab)
  let dst := u (L.outAddrs 0)
  match m with
  | .up e =>
    (10,u p.l)::(11,u e)::(13,src)::(15,dst)::(16,u (4*p.l))::(17,u t.1)::
    (19,u (t.1.val/4))::(20,u (t.1.val/4))::(21,u (49168*(t.1.val/4)))::
    (22,table)::(24,tabPtr L (t.1.val/4))::commonA
  | .down add =>
    (11,u p.l)::(12,u p.l)::(13,u add.toNat)::(14,u (p.l+1))::(16,src)::
    (17,u (L.inAddrs (quad add)))::(19,dst)::(20,u t.1)::(22,u (49168*p.l))::(23,table)::
    (25,tabPtr L p.l)::commonA

def tidReg : Mode → ℕ
  | .up _ => 787 | .down _ => 736

def pre1 : SymRegs := (tidReg m,u t.2)::common p L t
def keep1 : SymRegs := (tidReg m+1,follower t)::pre1 p L t

def post1 : SymRegs :=
  let stop : UInt64 := if 4*p.rows ≤ t.1.val then 1 else 0
  (match m with | .up _ => (800,stop) | .down _ => (749,stop)) :: keep1 p L t

def pre2 : SymRegs :=
  let regs := (tidReg m+1,follower t)::(tidReg m,u t.2)::(8,u L.scratchAddr)::statusRegs p L t
  let src := u (L.inAddrs m.src)
  let dst := u (L.outAddrs 0)
  let table := u (L.inAddrs m.tab)
  match m with
  | .up e =>
    (10,u p.l)::(11,u e)::(13,src)::(15,dst)::(17,u t.1)::(19,u (t.1.val/4))::(22,table)::regs
  | .down add =>
    (11,u p.l)::(12,u p.l)::(13,u add.toNat)::(14,u (p.l+1))::(16,src)::
    (17,u (L.inAddrs (quad add)))::(19,dst)::(20,u t.1)::(23,table)::regs

def post2 : SymRegs :=
  match m with
  | .up e => (1768,u e)::pre2 p L t
  | .down _ => pre2 p L t

def pairRegs : SymRegs :=
  let src := u (L.inAddrs m.src)
  let dst := u (L.outAddrs 0)
  let table := u (L.inAddrs m.tab)
  let r := p.row t.1
  let j := p.col t.1
  match m with
  | .up _ =>
    (13,src)::(15,dst)::(22,table)::(788,follower t)::(1769,u r)::(1773,0)::
    (1774,if r = j then 1 else 0)::(1775,u (49168*j))::(1777,tabPtr L j)::statusRegs p L t
  | .down add =>
    (11,u p.l)::(13,u add.toNat)::(14,u (p.l+1))::(16,src)::(17,u (L.inAddrs (quad add)))::
    (19,dst)::(23,table)::(1777,u r)::(1782,u j)::(1783,u (49168*j))::
    (1785,tabPtr L j)::statusRegs p L t

def pre3 : SymRegs :=
  match m with
  | .up _ => pairRegs p L t
  | .down _ => (2937,follower t)::pairRegs p L t

def post3 : SymRegs :=
  match m with
  | .up _ => pre3 p L t
  | .down _ => (2950,0)::pre3 p L t

def pre4 : SymRegs :=
  let pred := match m with | .up _ => 788 | .down _ => 4021
  [(0,u t.1),(2,u p.grid),(7,u L.statusAddr),(pred,follower t)]

def doneRegs (_ : GridId p) : SymRegs := []

end SigabaNeo.Lattices.GPU.Switching
