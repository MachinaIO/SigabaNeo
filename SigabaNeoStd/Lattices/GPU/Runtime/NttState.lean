import SigabaNeoStd.Lattices.GPU.Runtime.NttLevels
import SigabaNeoStd.Lattices.GPU.Runtime.NttMemory
import SigabaNeoStd.Lattices.GPU.Runtime.Transfers

namespace SigabaNeo.Lattices.GPU.Runtime.Ntt
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

open Regs Reduction DoubleWord BitOps SigabaNeo.Lattices.NTT
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {p j k m n a y : ℕ} {N : Mem} {s z : Thread}

open IntOp
variable {c : v.BlockId}

namespace Input
variable (v : Input) (L : PtxHeapLayout 1 1) (t : v.call.Id)

def common : Bindings :=
  [(7,L.paramsAddr),(8,v.n),(9,v.s.limbs),(10,low v.s.limbs 3),(19,v.rows),
   (21,inverse v.s.limbs),(22,bit v.inv),(23,v.s.width),(24,L.inViewsDescAddr),
   (25,plus (low v.s.limbs 3) 10),(27,t.2.val),(29,256),(30,v.n/2),(31,v.m 0),
   (38,bit (decide (v.n ≤ t.2.val))),(40,v.call.blocks),(41,bit (!v.inv)),
   (42,bit (decide (v.n ≤ t.2.val) || !v.inv)),(43,L.outViewsDescAddr),
   (44,bit (!decide (0 < v.n.log2))),(45,BitReverse.count v.n)]

def nextRow (p : ℕ) :=
  if p < v.rows then point 43 ((15,p)::v.common L t) else point 711 []

def regs (p : ℕ) : Bindings :=
  let d := v.field p
  [(15,p),(54,plus (plus L.paramsAddr (scaled d 3)) 72),(55,v.q p%B),
   (56,p*v.n),(61,plus (pairAddr L.paramsAddr v.s.limbs d) 72),
   (62,(Wide.mu (v.q p)).1),(63,(Wide.mu (v.q p)).2),(67,v.root p),(70,v.scale p)] ++
   v.common L t

def copyStart (p : ℕ) := point 68 (v.regs L t p)
def copyHead (p i : ℕ) :=
  if i < v.n then
    if v.s.width = 4 then point 73 ((72,i)::v.regs L t p)
    else point 96 ((91,i)::v.regs L t p)
  else point 117 (v.regs L t p)

def phaseRegs (p j : ℕ) : Bindings := (110,v.m j)::v.regs L t p
def gateRegs (p : ℕ) : ℕ → Bindings
  | 0 => v.regs L t p
  | j+1 => (413,2*v.m j)::v.phaseRegs L t p j

def gate (p j : ℕ) := point (if j = 0 then 117 else 524) (v.gateRegs L t p j)
def resumeAt (p j : ℕ) := point (if j = 0 then 118 else 525) (v.gateRegs L t p j)
def scaleStart (p : ℕ) := point 531 (v.regs L t p)
def inPhase (p j : ℕ) :=
  if j < v.n.log2 then point 120 (v.phaseRegs L t p j)
  else v.scaleStart L t p

def pairRegs (p j i : ℕ) : Bindings :=
  [(122,i),(116,v.gap j)] ++ v.phaseRegs L t p j

def pairEnd (p j : ℕ) := point 523 (v.phaseRegs L t p j)
def pairHead (p j i : ℕ) :=
  if i < v.n/2 then point 136 (v.pairRegs L t p j i) else v.pairEnd L t p j

def tailRow (p : ℕ) := point 706 (v.regs L t p)
def scaleHead (p i : ℕ) :=
  if i < v.n then
    if v.s.width = 4 then point 536 ((419,i)::v.regs L t p)
    else point 622 ((485,i)::v.regs L t p)
  else v.tailRow L t p
end Input

theorem Valid.blocks (h : Valid v) : 0 < v.call.blocks := by
  have := v.call.step_pos h.work;unfold Invocation.step at this;omega

theorem Input.firstRow (v : Input) (c : v.BlockId) : v.Active c c.val := by
  have b : c.val < v.call.blocks := by have := c.isLt;have := v.call.grid_eq;omega
  have u : v.call.blocks ≤ v.rows := by
    change min ((v.rows*256+255)/256) (2^31-1) ≤ v.rows
    omega
  exact ⟨b.trans_le u,Nat.mod_eq_of_lt b⟩

theorem Valid.first (h : Valid v) : shr v.n 1 = v.n/2 :=
  (shr_eq h.n64 (by decide)).trans (by rw [pow_one])

def continuing (m n : ℕ) :=
  both (AluOp.apply (.setp .ne 64 true) [m,0]) (ltU 64 m n)

theorem continuing_eq (h : Valid v) (hj : j ≤ v.n.log2) :
    continuing (v.m j) v.n = bit (decide (j < v.n.log2)) := by
  rw [continuing,ne64 (h.m_lt hj) (by decide),ltU_eq (h.m_lt hj) h.n64,both_eq]
  apply congrArg IntOp.bit
  rw [Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  exact h.active hj

theorem incBound (hi : i < n) (bound : n < 2^62) :
    plus i 256 = i+256 ∧ IntOp.taken (ltU 64 (plus i 256) n) = decide (i+256 < n) := by
  have e : plus i 256 = i+256 := (plus_eq ..).trans (Nat.mod_eq_of_lt (by unfold base;omega))
  rw [e,lt_branch (by omega) (by omega)]
  exact ⟨rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Runtime.Ntt
