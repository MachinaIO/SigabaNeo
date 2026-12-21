import ExpLUT.Arithmetic

namespace ExpLUT
open Lachesis Lachesis.Front

/-- Prefix shared by the small and smallNoisy peDecode kernels in the
    production translation unit. The offsets are for the two message fields. -/
def decodeHead (exitPC : Nat) (ctOffset pkOffset : Int) : Code := [
  (none,.ld .weak (.sp .param) 4 [3] (.imm 524288)),
  (none,.ld .weak (.sp .param) 8 [4] (.imm 262168)),
  (none,.ld .weak (.sp .param) 8 [5] (.imm 262160)),
  (none,.ld .weak (.sp .param) 8 [6] (.imm 262152)),
  (none,.ld .weak (.sp .param) 8 [7] (.imm 262144)),
  (none,.alu .mov 8 [.reg 4]),
  (none,.alu .mov 9 [.reg 0]),
  (none,.alu .mov 10 [.reg 1]),
  (none,.alu .mov 11 [.reg 2]),
  (none,.alu (.madLo 32) 12 [.reg 10,.reg 9,.reg 11]),
  (none,.alu (.setp .ge 32 true) 13 [.reg 12,.reg 3]),
  (some (13,true),.bra exitPC),
  (none,.alu .mov 14 [.reg 5]),
  (none,.alu .mov 15 [.reg 6]),
  (none,.alu .mov 16 [.reg 7]),
  (none,.ld .weak (.sp .global) 8 [17] (.disp 16 64 0)),
  (none,.ld .weak (.sp .global) 8 [18] (.disp 14 64 ctOffset)),
  (none,.ld .weak (.sp .global) 8 [19] (.disp 15 64 pkOffset)),
  (none,.alu (.add 64) 20 [.reg 18,.reg 17]),
  (none,.alu (.sub 64) 21 [.reg 20,.reg 19]),
  (none,.alu (.setp .lt 64 false) 22 [.reg 21,.reg 17]),
  (none,.alu .selp 23 [.imm 0,.reg 17,.reg 22]),
  (none,.alu (.sub 64) 24 [.reg 21,.reg 23])]

def decodeArgs (res ct pk ring : Nat) : List Access := [
  .read (.sp .param) 4 524288 1, .read (.sp .param) 8 262168 res,
  .read (.sp .param) 8 262160 ct, .read (.sp .param) 8 262152 pk,
  .read (.sp .param) 8 262144 ring]

def decodeReads (ctOffset pkOffset : Int) (res ct pk ring q y z : Nat) :=
  decodeArgs res ct pk ring ++ [.read (.sp .global) 8 (address ring 0) q,
    .read (.sp .global) 8 (address ct ctOffset) y,
    .read (.sp .global) 8 (address pk pkOffset) z]

/-- launch(1, peDecode) runs a single CTA of width 32. Every other thread
    exits with no global access. -/
theorem decode_inactive (e : E) (tail : Code) (exitPC : Nat) (ctOffset pkOffset : Int)
    (res ct pk ring t : Nat) (ht : 0 < t) (ht' : t < 32)
    (h0 : e.initial 0 = some 32) (h1 : e.initial 1 = some 0) (h2 : e.initial 2 = some t)
    (hb : e.code = decodeHead exitPC ctOffset pkOffset ++ tail) (he : e.entry = 0)
    (hx : e.code[exitPC]? = some (none,.exit))
    (ok : ∀ a ∈ decodeArgs res ct pk ring, Access.backed e a) :
    Progress e e.start (decodeArgs res ct pk ring) := by
  refine prefixCert ?_ hb he ok
  repeat first | refine Cert.alu _ rfl rfl rfl ?_ | refine Cert.load rfl ?_
  refine Cert.alu [32] ?_ rfl rfl (Cert.alu [0] ?_ rfl rfl (Cert.alu [t] ?_ rfl rfl ?_))
  · simp [Env.start, TState.set, TState.adv, TState.val, h0]
  · simp [Env.start, TState.set, TState.adv, TState.val, h1]
  · simp [Env.start, TState.set, TState.adv, TState.val, h2]
  refine Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl (Cert.early rfl ?_ hx))
  have h : AluOp.apply (.setp .ge 32 true) [AluOp.apply (.madLo 32) [0,32,t],1] = 1 := by
    simp [AluOp.apply, Cmp.on, Cmp.test, toInt]
    split_ifs <;> omega
  exact congrArg some h

/-- The active thread computes (ct.message - pk.message[1]) for tower and
    coefficient zero in register 24. Subsequent row subtraction and decoding
    still require a proof for the tail. -/
theorem decode_active (e : E) (tail : Code) (exitPC : Nat) (ctOffset pkOffset : Int)
    (res ct pk ring q y z : Nat) (hy : y < q) (hz : z < q) (hq : 2*q < B)
    (h0 : e.initial 0 = some 32) (h1 : e.initial 1 = some 0) (h2 : e.initial 2 = some 0)
    (hb : e.code = decodeHead exitPC ctOffset pkOffset ++ tail) (he : e.entry = 0)
    (ok : ∀ a ∈ decodeReads ctOffset pkOffset res ct pk ring q y z, Access.backed e a) :
    Path e (fun s => s.pc = 23 ∧ s.regs 24 = some ((y+q-z)%q))
      e.start (decodeReads ctOffset pkOffset res ct pk ring q y z) := by
  refine prefixCert ?_ hb he ok
  repeat first | refine Cert.alu _ rfl rfl rfl ?_ | refine Cert.load rfl ?_
  refine Cert.alu [32] ?_ rfl rfl (Cert.alu [0] ?_ rfl rfl (Cert.alu [0] ?_ rfl rfl ?_))
  · simp [Env.start, TState.set, TState.adv, TState.val, h0]
  · simp [Env.start, TState.set, TState.adv, TState.val, h1]
  · simp [Env.start, TState.set, TState.adv, TState.val, h2]
  refine Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl (Cert.skip rfl ?_))
  repeat first | refine Cert.alu _ rfl rfl rfl ?_ | refine Cert.load rfl ?_
  refine Cert.reached ⟨?_, congrArg some (diff_eq hy hz hq)⟩
  change e.entry + 23 = 23
  rw [he]

#print axioms decode_inactive
#print axioms decode_active
end ExpLUT
