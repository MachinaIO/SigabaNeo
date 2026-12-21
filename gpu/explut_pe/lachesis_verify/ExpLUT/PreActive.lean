import ExpLUT.Inactive

namespace ExpLUT
open Lachesis Lachesis.Front

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

/-- Each checked prefix includes the pending instruction at its cut. -/
def setupActiveHead : Code := setupHead ++ [
  (none,.alu (.add 64) 10 [.reg 5,.imm 2320]),
  (none,.ld .weak (.sp .global) 8 [11] (.disp 5 64 2320)),
  (none,.ld .weak (.sp .global) 8 [12] (.disp 5 64 2328)),
  (none,.ld .weak (.sp .global) 8 [13] (.disp 5 64 2344)),
  (none,.ld .weak (.sp .global) 8 [14] (.disp 5 64 2352)),
  (none,.ld .weak (.sp .global) 1 [15,16] (.disp 5 64 2360))]

def sampleActiveHead : Code := sampleHead ++ [
  (none,.alu (.mulLo 64) 22 [.reg 20,.reg 8]),
  (none,.alu (.add 64) 23 [.reg 3,.imm 3168]),
  (none,.alu (.add 64) 24 [.reg 23,.imm 3144]),
  (none,.alu .mov 25 [.imm 0]),
  (none,.st .weak (.sp .local) 8 (.disp 23 64 3144) [.reg 25])]

def setupReads (a b sh sl rh rl : Nat) :=
  params [a,b] ++ [
    Access.read (.sp .global) 8 (address a 2320) sh,
    Access.read (.sp .global) 8 (address a 2328) sl,
    Access.read (.sp .global) 8 (address a 2344) rh,
    Access.read (.sp .global) 8 (address a 2352) rl]

/-- The four scalar words form the two Q64.64 magnitudes of Input.s and Input.r.
The flags of Input.r are the next vector load. -/
def setupPoint (e : E) (a b sh sl rh rl : Nat) (s : S) : Prop :=
  s.pc = 14 ∧ s.regs 4 = some b ∧ s.regs 5 = some a ∧
  s.regs 10 = some (address a 2320) ∧
  s.regs 11 = some sh ∧ s.regs 12 = some sl ∧
  s.regs 13 = some rh ∧ s.regs 14 = some rl ∧
  e.code[s.pc]? = some (none,.ld .weak (.sp .global) 1 [15,16] (.disp 5 64 2360)) ∧
  s.val e (.disp 5 64 2360) = some (address a 2360)

theorem setup_active (a b sh sl rh rl : Nat) (e : E) (tail : Code)
    (h0 : e.initial 0 = some 0) (h1 : e.initial 1 = some 0)
    (hb : e.code = setupActiveHead ++ tail) (he : e.entry = 0)
    (ok : ∀ x ∈ setupReads a b sh sl rh rl, Access.backed e x) :
    Path e (setupPoint e a b sh sl rh rl) e.start (setupReads a b sh sl rh rl) := by
  refine prefixCert ?_ hb he ok
  refine Cert.load rfl (Cert.load rfl ?_)
  refine Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl ?_)
  refine Cert.alu [0] ?_ rfl rfl (Cert.alu [0] ?_ rfl rfl ?_)
  · simp [Env.start, TState.set, TState.adv, TState.val, h0]
  · simp [Env.start, TState.set, TState.adv, TState.val, h1]
  refine Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl (Cert.skip rfl ?_))
  refine Cert.alu _ rfl rfl rfl ?_
  repeat refine Cert.load rfl ?_
  refine Cert.reached ⟨?_,rfl,rfl,?_,rfl,rfl,rfl,rfl,?_,rfl⟩
  · change e.entry + 14 = 14
    rw [he]
  · change some (add a 2320) = _
    simp only [add, AluOp.apply, address, ofInt]
    congr 1
  · change e.code[e.entry + 14]? = _
    rw [he, hb]
    rfl

/-- The tape offset counts 64-bit words. The first pending write instead uses
the thread's local memory, at the decoded depot base plus 3168 + 3144. -/
def samplePoint (e : E) (a b w coins size count draw i : Nat) (s : S) : Prop :=
  s.pc = 24 ∧ s.regs 12 = some a ∧ s.regs 5 = some b ∧
  s.regs 14 = some w ∧ s.regs 13 = some coins ∧ s.regs 11 = some draw ∧
  s.regs 20 = some i ∧ s.regs 22 = some (i * size % B) ∧
  (count * size ≤ B → s.regs 22 = some (i * size)) ∧
  s.regs 24 = some 2365608 ∧
  e.code[s.pc]? = some (none,.st .weak (.sp .local) 8 (.disp 23 64 3144) [.reg 25]) ∧
  s.val e (.disp 23 64 3144) = some 2365608 ∧ s.val e (.reg 25) = some 0

private def sampleIndex (c dim t : Nat) :=
  add (AluOp.apply (.mulWide 32 false) [c,dim]) (AluOp.apply (.cvt 64 32 false) [t])

private theorem sampleIndex_eq {c dim t : Nat} (hc : c < 2^32) (hd : dim < 2^32)
    (ht : t < 2^32) (hi : c*dim+t < B) : sampleIndex c dim t = c*dim+t := by
  have hw : AluOp.apply (.mulWide 32 false) [c,dim] = c*dim := by
    simp only [AluOp.apply, product, Bool.false_eq_true, ite_false,
      Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd, ofInt]
    norm_cast
    unfold B at hi
    exact Nat.mod_eq_of_lt (by omega)
  have ht' : AluOp.apply (.cvt 64 32 false) [t] = t := by
    change t % 2^32 % B = t
    rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (by omega)]
  rw [sampleIndex, hw, ht']
  exact Nat.mod_eq_of_lt hi

theorem sample_active (a b w coins size count draw dim c t : Nat) (e : E) (tail : Code)
    (hc : c < 2^32) (hd : dim < 2^32) (ht : t < 2^32)
    (hn : c*dim+t < count)
    (h0 : e.initial 0 = some c) (h1 : e.initial 1 = some dim) (h2 : e.initial 2 = some t)
    (hb : e.code = sampleActiveHead ++ tail) (he : e.entry = 0)
    (ok : ∀ x ∈ sampleArgs a b w coins size count draw, Access.backed e x) :
    Path e (samplePoint e a b w coins size count draw (c*dim+t)) e.start
      (sampleArgs a b w coins size count draw) := by
  have hcount : count < B :=
    (ok (.read (.sp .param) 8 (2^18*6) count) (by simp [sampleArgs, params])).1
  have hi := hn.trans hcount
  have idx := sampleIndex_eq hc hd ht hi
  have active : AluOp.apply (.setp .ge 64 false) [sampleIndex c dim t,count] = 0 := by
    rw [idx]
    simp only [AluOp.apply, Cmp.on, Cmp.test, Bool.false_eq_true, ite_false,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hcount]
    simp
    exact_mod_cast hn
  refine prefixCert ?_ hb he ok
  repeat first | refine Cert.alu _ rfl rfl rfl ?_ | refine Cert.load rfl ?_
  refine Cert.alu [c] ?_ rfl rfl (Cert.alu [dim] ?_ rfl rfl
    (Cert.alu _ rfl rfl rfl (Cert.alu [t] ?_ rfl rfl ?_)))
  · simp [Env.start, TState.set, TState.adv, TState.val, h0]
  · simp [Env.start, TState.set, TState.adv, TState.val, h1]
  · simp [Env.start, TState.set, TState.adv, TState.val, h2]
  refine Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl
    (Cert.alu _ rfl rfl rfl (Cert.skip (congrArg some active) ?_)))
  repeat refine Cert.alu _ rfl rfl rfl ?_
  refine Cert.reached ⟨?_,rfl,rfl,rfl,rfl,rfl,congrArg some idx,?_,?_,rfl,?_,rfl,rfl⟩
  · change e.entry + 24 = 24
    rw [he]
  · change some (sampleIndex c dim t * size % B) = _
    rw [idx]
  · intro fit
    change some (sampleIndex c dim t * size % B) = _
    rw [idx]
    by_cases hs : size = 0
    · simp [hs]
    · rw [Nat.mod_eq_of_lt ((Nat.mul_lt_mul_of_pos_right hn (Nat.pos_of_ne_zero hs)).trans_le fit)]
  · change e.code[e.entry + 24]? = _
    rw [he, hb]
    rfl

#print axioms setup_active
#print axioms sample_active
end ExpLUT
