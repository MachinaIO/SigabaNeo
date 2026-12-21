import ExpLUT.Kernels
namespace ExpLUT
open Lachesis Lachesis.Front

/-- Decode.lean checks these prefixes, the special registers and the exit targets
against the two large entries. Both proofs allow arbitrary intervening code. -/
def setupHead : Code := [
  (none,.ld .weak (.sp .param) 8 [2] (.imm 262144)),
  (none,.ld .weak (.sp .param) 8 [3] (.imm 524288)),
  (none,.alu .mov 4 [.reg 3]), (none,.alu .mov 5 [.reg 2]),
  (none,.alu .mov 6 [.reg 0]), (none,.alu .mov 7 [.reg 1]),
  (none,.alu (.or 32) 8 [.reg 7,.reg 6]),
  (none,.alu (.setp .ne 32 true) 9 [.reg 8,.imm 0]),
  (some (9,true),.bra 3804)]

def sampleHead : Code := [
  (none,.alu .mov 3 [.imm 2359296]),
  (none,.ld .weak (.sp .param) 8 [4] (.imm 262144)),
  (none,.ld .weak (.sp .param) 8 [5] (.imm 524288)),
  (none,.ld .weak (.sp .param) 8 [6] (.imm 786432)),
  (none,.ld .weak (.sp .param) 8 [7] (.imm 1048576)),
  (none,.ld .weak (.sp .param) 4 [8] (.imm 1310720)),
  (none,.ld .weak (.sp .param) 4 [9] (.imm 1572864)),
  (none,.ld .weak (.sp .param) 8 [10] (.imm 1835008)),
  (none,.alu .mov 11 [.reg 10]), (none,.alu .mov 12 [.reg 4]),
  (none,.alu .mov 13 [.reg 7]), (none,.alu .mov 14 [.reg 6]),
  (none,.alu .mov 15 [.reg 0]), (none,.alu .mov 16 [.reg 1]),
  (none,.alu .mov 17 [.reg 2]),
  (none,.alu (.madLo 32) 18 [.reg 16,.reg 15,.reg 17]),
  (none,.alu (.setp .ge 32 true) 19 [.reg 18,.reg 9]),
  (some (19,true),.bra 10078)]

def sampleArgs (a b w coins size count draw : Nat) :=
  params [a,b,w,coins] ++ [.read (.sp .param) 4 1310720 size,
    .read (.sp .param) 4 1572864 count, .read (.sp .param) 8 1835008 draw]

private theorem flag {c t : Nat} (hc : c < 2^32) (ht : t < 2^32) (hn : c ≠ 0 ∨ t ≠ 0) :
    AluOp.apply (.setp .ne 32 true) [AluOp.apply (.or 32) [c,t],0] = 1 := by
  have h : c ||| t < 2^32 := Nat.or_lt_two_pow hc ht
  have hn' : c ||| t ≠ 0 := by simp [Nat.or_eq_zero_iff]; omega
  simp only [AluOp.apply, Nat.mod_eq_of_lt h, Cmp.on, Cmp.test, toInt, ite_true]
  split_ifs <;> simp_all
  omega

theorem setup_inactive (a b c t : Nat) (e : E) (tail : Code)
    (hc : c < 2^32) (ht : t < 2^32) (hn : c ≠ 0 ∨ t ≠ 0)
    (h0 : e.initial 0 = some t) (h1 : e.initial 1 = some c)
    (hb : e.code = setupHead ++ tail) (he : e.entry = 0)
    (hx : e.code[3804]? = some (none,.exit))
    (ok : ∀ x ∈ params [a,b], Access.backed e x) : Progress e e.start (params [a,b]) := by
  refine prefixCert ?_ hb he ok
  refine Cert.load rfl (Cert.load rfl ?_)
  refine Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl ?_)
  refine Cert.alu [t] ?_ rfl rfl (Cert.alu [c] ?_ rfl rfl ?_)
  · simp [Env.start, TState.set, TState.adv, TState.val, h0]
  · simp [Env.start, TState.set, TState.adv, TState.val, h1]
  refine Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl (Cert.early rfl ?_ hx))
  exact congrArg some (flag hc ht hn)

theorem sample_inactive (a b w coins size count draw dim c t : Nat) (e : E) (tail : Code)
    (hi : c*dim+t < 2^31) (hn : count ≤ c*dim+t)
    (h0 : e.initial 0 = some dim) (h1 : e.initial 1 = some c) (h2 : e.initial 2 = some t)
    (hb : e.code = sampleHead ++ tail) (he : e.entry = 0)
    (hx : e.code[10078]? = some (none,.exit))
    (ok : ∀ x ∈ sampleArgs a b w coins size count draw, Access.backed e x) :
    Progress e e.start (sampleArgs a b w coins size count draw) := by
  refine prefixCert ?_ hb he ok
  repeat first | refine Cert.alu _ rfl rfl rfl ?_ | refine Cert.load rfl ?_
  refine Cert.alu [dim] ?_ rfl rfl (Cert.alu [c] ?_ rfl rfl (Cert.alu [t] ?_ rfl rfl ?_))
  · simp [Env.start, TState.set, TState.adv, TState.val, h0]
  · simp [Env.start, TState.set, TState.adv, TState.val, h1]
  · simp [Env.start, TState.set, TState.adv, TState.val, h2]
  refine Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl (Cert.early rfl ?_ hx))
  have h : AluOp.apply (.setp .ge 32 true) [AluOp.apply (.madLo 32) [c,dim,t],count] = 1 := by
    simp only [AluOp.apply, Cmp.on, Cmp.test, toInt, ite_true,
      Nat.mod_eq_of_lt (show c*dim+t < 2^32 by omega),
      Nat.mod_eq_of_lt (show count < 2^32 by omega)]
    split_ifs <;> simp_all <;> omega
  exact congrArg some h

#print axioms setup_inactive
#print axioms sample_inactive
end ExpLUT
