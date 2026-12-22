import ExpLUT.FlowFactorSpec
import ExpLUT.FlowSteps

/-! Verified footprint and clock for one family of dense factorization steps. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

macro "fpay" : tactic => `(tactic| (simp [Nat.sub_sub] <;> omega))

macro "finfer" : tactic => `(tactic|
  (simp [value, AluOp.apply, put, toInt, ofInt, Cmp.on, Cmp.test, product] <;>
     (first | omega | (split_ifs <;> omega))))

macro "fcput " n:term : tactic => `(tactic| refine Safe.calc (v := $n) rfl ?_ (by fpay) ?_)

macro "fcstore " n:term : tactic => `(tactic| refine Safe.write (w' := $n) rfl ?_ (by fpay) ?_)

macro "fcload" : tactic => `(tactic| refine Safe.read rfl ?_ (by fpay) ?_)

macro "fcsplit" : tactic => `(tactic| refine Safe.both rfl (by fpay) ?_ ?_)

macro "fcaddr" : tactic => `(tactic|
  (simp [value,put,ofInt,Factor.port,Factor.read,Factor.write,stack,populated,inside,Factor.input,Factor.own] <;>
   try omega))

macro "fcsmall" : tactic => `(tactic|
  (simp only [frect,fsquare,frows,fcolumns,fdiag,finput,froots,ftraps,flower,fscale,fstatus] at *))

theorem Safe.nz {g : Graph} {p : Contract} {x : File} {i b w : Nat} {j k : Target} {d : Reg}
    (node : g.node i = .branch d j k) (test : x d ≠ 0)
    (pos : j.gap+1 ≤ b) (cont : Safe g p j.key x w (b-(j.gap+1))) :
    Safe g p i x w b :=
  Safe.branch node (by simp [test]) pos cont

theorem Safe.zero {g : Graph} {p : Contract} {x : File} {i b w : Nat} {j k : Target} {d : Reg}
    (node : g.node i = .branch d j k) (test : x d = 0)
    (pos : k.gap+1 ≤ b) (cont : Safe g p k.key x w (b-(k.gap+1))) :
    Safe g p i x w b :=
  Safe.branch node (by simp [test]) pos cont

macro "fcyes" : tactic => `(tactic| refine Safe.nz rfl (by simp [put]) (by fpay) ?_)
macro "fcno" : tactic => `(tactic| refine Safe.zero rfl (by simp [put]) (by fpay) ?_)

theorem factor_status (f : Factor) (x : File) (w b : Nat) (hb : 8 ≤ b)
    (h0 : x 0 = 32) (h1 : x 1 = 0) (h2 : x 2 = f.slot) (h7 : x 7 = f.base) :
    f.cost 2257 x w b := by
  have hm := f.room
  have hi := f.active
  unfold Factor.cost
  fcput f.slot
  · simp [value,AluOp.apply,h2]
  fcput 32
  · simp [value,AluOp.apply,put,h0]
  fcput 0
  · simp [value,AluOp.apply,put,h1]
  fcput f.slot
  · finfer
  fcput f.slot
  · finfer
  fcput (f.base + f.slot)
  · simp [value,AluOp.apply,put,h7];omega
  fcstore w
  · fcaddr
  exact Safe.stop rfl (by fpay)

macro "fcexit " f:term:max : tactic =>
  `(tactic| (apply factor_status $f <;> (first | fpay | (simp [put, *]))))

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.Safe.nz
#print axioms Flow.Safe.zero
#print axioms Flow.factor_status
end ExpLUT
