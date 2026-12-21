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
  (some (9,true),.bra 3847)]

def sampleHead : Code := [
  (none,.alu .mov 3 [.imm 2359296]),
  (none,.ld .weak (.sp .param) 8 [4] (.imm 262144)),
  (none,.ld .weak (.sp .param) 8 [5] (.imm 524288)),
  (none,.ld .weak (.sp .param) 8 [6] (.imm 786432)),
  (none,.ld .weak (.sp .param) 8 [7] (.imm 1048576)),
  (none,.ld .weak (.sp .param) 8 [8] (.imm 1310720)),
  (none,.ld .weak (.sp .param) 8 [9] (.imm 1572864)),
  (none,.ld .weak (.sp .param) 8 [10] (.imm 1835008)),
  (none,.alu .mov 11 [.reg 10]), (none,.alu .mov 12 [.reg 4]),
  (none,.alu .mov 13 [.reg 7]), (none,.alu .mov 14 [.reg 6]),
  (none,.alu .mov 15 [.reg 0]), (none,.alu .mov 16 [.reg 1]),
  (none,.alu (.mulWide 32 false) 17 [.reg 15,.reg 16]),
  (none,.alu .mov 18 [.reg 2]),
  (none,.alu (.cvt 64 32 false) 19 [.reg 18]),
  (none,.alu (.add 64) 20 [.reg 17,.reg 19]),
  (none,.alu (.setp .ge 64 false) 21 [.reg 20,.reg 9]),
  (some (21,true),.bra 11322)]

def sampleArgs (a b w coins size count draw : Nat) :=
  params [a,b,w,coins,size,count,draw]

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
    (hx : e.code[3847]? = some (none,.exit))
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
    (hc : c < 2^32) (hd : dim < 2^32) (ht : t < 2^32)
    (hi : c*dim+t < 2^64) (hn : count ≤ c*dim+t)
    (h0 : e.initial 0 = some c) (h1 : e.initial 1 = some dim) (h2 : e.initial 2 = some t)
    (hb : e.code = sampleHead ++ tail) (he : e.entry = 0)
    (hx : e.code[11322]? = some (none,.exit))
    (ok : ∀ x ∈ sampleArgs a b w coins size count draw, Access.backed e x) :
    Progress e e.start (sampleArgs a b w coins size count draw) := by
  refine prefixCert ?_ hb he ok
  repeat first | refine Cert.alu _ rfl rfl rfl ?_ | refine Cert.load rfl ?_
  refine Cert.alu [c] ?_ rfl rfl (Cert.alu [dim] ?_ rfl rfl
    (Cert.alu _ rfl rfl rfl (Cert.alu [t] ?_ rfl rfl ?_)))
  · simp [Env.start, TState.set, TState.adv, TState.val, h0]
  · simp [Env.start, TState.set, TState.adv, TState.val, h1]
  · simp [Env.start, TState.set, TState.adv, TState.val, h2]
  refine Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl
    (Cert.alu _ rfl rfl rfl (Cert.early rfl ?_ hx)))
  have hw : AluOp.apply (.mulWide 32 false) [c,dim] = c*dim := by
    simp only [AluOp.apply, product, Bool.false_eq_true, ite_false,
      Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd, ofInt]
    norm_cast
    exact Nat.mod_eq_of_lt (by omega)
  have h : AluOp.apply (.setp .ge 64 false)
      [add (AluOp.apply (.mulWide 32 false) [c,dim])
        (AluOp.apply (.cvt 64 32 false) [t]),count] = 1 := by
    rw [hw]
    simp only [Bool.false_eq_true, ite_false, add, AluOp.apply, Cmp.on, Cmp.test, Nat.mod_eq_of_lt ht,
      Nat.mod_eq_of_lt (show t < 2^64 by omega), Nat.mod_eq_of_lt hi,
      Nat.mod_eq_of_lt (show count < 2^64 by omega)]
    simp
    exact_mod_cast hn
  exact congrArg some h

#print axioms setup_inactive
#print axioms sample_inactive
end ExpLUT
