import ExpLUT.Inactive
import ExpLUT.Limbs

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

/-- Actual setup gate and the beginning of Scale.init, through both words
of its first fixed-point square. -/
def setupScaleHead : Code := setupActiveHead ++ [
  (none,.ld .weak (.sp .global) 8 [17] (.disp 5 64 2368)),
  (none,.ld .weak (.sp .global) 8 [18] (.disp 5 64 2376)),
  (none,.ld .weak (.sp .global) 1 [19,20] (.disp 5 64 2384)),
  (none,.ld .weak (.sp .global) 1 [21] (.disp 5 64 2337)),
  (none,.alu (.setp .ne 16 true) 22 [.reg 21,.imm 0]),
  (none,.alu .mov 23 [.imm 0]),
  (some (22,true),.bra 30),
  (none,.ld .weak (.sp .global) 1 [24] (.disp 10 64 16)),
  (none,.alu (.setp .ne 16 true) 25 [.reg 24,.imm 0]),
  (some (25,true),.bra 30),
  (none,.alu (.setp .ne 64 true) 26 [.reg 11,.imm 0]),
  (none,.alu .mov 23 [.imm 1]),
  (some (26,true),.bra 30),
  (none,.alu (.setp .ne 64 true) 27 [.reg 12,.imm 0]),
  (none,.alu .selp 23 [.imm 1,.imm 0,.reg 27]),
  (none,.alu (.setp .eq 16 true) 28 [.reg 23,.imm 0]),
  (none,.alu .mov 29 [.imm 0]),
  (none,.alu .mov 30 [.reg 29]),
  (some (28,true),.bra 3844),
  (none,.alu (.or 16) 31 [.reg 16,.reg 15]),
  (none,.alu (.and 16) 32 [.reg 31,.imm 255]),
  (none,.alu (.setp .ne 16 true) 33 [.reg 32,.imm 0]),
  (none,.alu .mov 34 [.imm 0]),
  (some (33,true),.bra 44),
  (none,.alu (.setp .ne 64 true) 35 [.reg 13,.imm 0]),
  (none,.alu .mov 34 [.imm 1]),
  (some (35,true),.bra 44),
  (none,.alu (.setp .ne 64 true) 36 [.reg 14,.imm 0]),
  (none,.alu .selp 34 [.imm 1,.imm 0,.reg 36]),
  (none,.alu (.setp .eq 16 true) 37 [.reg 34,.imm 0]),
  (none,.alu .mov 30 [.reg 29]),
  (some (37,true),.bra 3844),
  (none,.alu (.or 16) 38 [.reg 20,.reg 19]),
  (none,.alu (.and 16) 39 [.reg 38,.imm 255]),
  (none,.alu (.setp .ne 16 true) 40 [.reg 39,.imm 0]),
  (none,.alu .mov 41 [.imm 0]),
  (some (40,true),.bra 57),
  (none,.alu (.setp .ne 64 true) 42 [.reg 17,.imm 0]),
  (none,.alu .mov 41 [.imm 1]),
  (some (42,true),.bra 57),
  (none,.alu (.setp .ne 64 true) 43 [.reg 18,.imm 0]),
  (none,.alu .selp 41 [.imm 1,.imm 0,.reg 43]),
  (none,.alu (.setp .eq 16 true) 44 [.reg 41,.imm 0]),
  (none,.alu .mov 30 [.reg 29]),
  (some (44,true),.bra 3844),
  (none,.alu (.mulHi 64 false) 45 [.reg 11,.reg 12]),
  (none,.alu (.mulLo 64) 46 [.reg 11,.reg 11]),
  (none,.alu (.add 64) 47 [.reg 45,.reg 46]),
  (none,.alu (.mulLo 64) 48 [.reg 12,.reg 11]),
  (none,.alu (.mulHi 64 false) 49 [.reg 12,.reg 12]),
  (none,.alu (.add 64) 50 [.reg 49,.reg 48]),
  (none,.alu (.setp .lt 64 false) 51 [.reg 50,.reg 49]),
  (none,.alu .selp 52 [.imm 1,.imm 0,.reg 51]),
  (none,.alu (.add 64) 53 [.reg 47,.reg 52]),
  (none,.alu (.mulHi 64 false) 54 [.reg 12,.reg 11]),
  (none,.alu (.add 64) 55 [.reg 53,.reg 54]),
  (none,.alu (.add 64) 56 [.reg 50,.reg 48]),
  (none,.alu (.setp .lt 64 false) 57 [.reg 56,.reg 50]),
  (none,.alu .selp 58 [.imm 1,.imm 0,.reg 57]),
  (none,.alu (.add 64) 59 [.reg 55,.reg 58]),
  (none,.alu .mov 60 [.imm 1])]

def setupStatusTail : Code := [
  (none,.ld .weak (.sp .param) 8 [2842] (.imm 786432)),
  (none,.alu .mov 2843 [.reg 2842]),
  (none,.st .weak (.sp .global) 4 (.disp 2843 64 0) [.reg 30]),
  (none,.exit),
  (none,.exit)]

def sampleGridHead : Code := sampleActiveHead ++ [
  (none,.alu .mov 26 [.imm 65536]),
  (none,.st .weak (.sp .local) 8 (.disp 23 64 3152) [.reg 26]),
  (none,.alu (.add 64) 27 [.reg 23,.imm 3160]),
  (none,.alu .mov 28 [.imm 0]),
  (none,.st .weak (.sp .local) 1 (.disp 23 64 3160) [.reg 28,.reg 28]),
  (none,.st .weak (.sp .local) 8 (.disp 23 64 3080) [.reg 25]),
  (none,.st .weak (.sp .local) 8 (.disp 23 64 3096) [.reg 25]),
  (none,.st .weak (.sp .local) 8 (.disp 23 64 3104) [.reg 25]),
  (none,.st .weak (.sp .local) 1 (.disp 23 64 3112) [.reg 28,.reg 28]),
  (none,.alu .mov 29 [.imm 1]),
  (none,.st .weak (.sp .local) 8 (.disp 23 64 3120) [.reg 29]),
  (none,.st .weak (.sp .local) 8 (.disp 23 64 3128) [.reg 25]),
  (none,.st .weak (.sp .local) 1 (.disp 23 64 3136) [.reg 28,.reg 28]),
  (none,.alu .mov 30 [.imm 281474976710656]),
  (none,.st .weak (.sp .local) 8 (.disp 23 64 3088) [.reg 30]),
  (none,.alu .mov 31 [.imm 48]),
  (none,.st .weak (.sp .local) 8 (.disp 23 64 3072) [.reg 31]),
  (none,.alu .mov 32 [.reg 25]),
  (none,.alu .mov 33 [.reg 25]),
  (none,.ld .weak (.sp .local) 8 [34] (.disp 24 64 (-56))),
  (none,.alu (.shr 64 false) 35 [.reg 25,.imm 1]),
  (none,.alu (.mulLo 64) 36 [.reg 34,.reg 35]),
  (none,.alu (.and 64) 37 [.reg 25,.imm 1]),
  (none,.alu (.mulLo 64) 38 [.reg 37,.imm 24]),
  (none,.alu (.add 64) 39 [.reg 23,.reg 38]),
  (none,.alu (.add 64) 40 [.reg 39,.imm 3112]),
  (none,.ld .weak (.sp .local) 1 [41,42] (.disp 39 64 3112)),
  (none,.alu (.setp .eq 16 true) 43 [.reg 41,.imm 0]),
  (none,.ld .weak (.sp .local) 8 [44] (.disp 39 64 3096)),
  (some (43,true),.bra 67),
  (none,.alu (.setp .ne 16 true) 45 [.reg 42,.imm 0]),
  (none,.alu .selp 46 [.imm 1,.imm 0,.reg 45]),
  (none,.alu (.setp .lt 64 false) 47 [.reg 44,.reg 36]),
  (some (47,true),.bra 60),
  (none,.bra 74),
  (none,.ld .weak (.sp .local) 8 [48] (.disp 40 64 (-8))),
  (none,.alu (.setp .ne 64 true) 49 [.reg 48,.imm 0]),
  (none,.alu .selp 50 [.imm 18446744073709551615,.imm 0,.reg 49]),
  (none,.alu (.sub 64) 51 [.reg 36,.reg 44]),
  (none,.alu (.add 64) 52 [.reg 51,.reg 50]),
  (none,.alu (.neg 64) 53 [.reg 48]),
  (none,.bra 76),
  (none,.alu (.setp .ne 16 true) 54 [.reg 42,.imm 0]),
  (none,.alu (.add 64) 52 [.reg 44,.reg 36]),
  (none,.alu (.setp .lt 64 false) 55 [.reg 52,.reg 44]),
  (none,.ld .weak (.sp .local) 8 [53] (.disp 40 64 (-8))),
  (none,.alu (.or 1) 56 [.reg 54,.reg 55]),
  (none,.alu .selp 46 [.imm 1,.imm 0,.reg 56]),
  (none,.bra 76),
  (none,.alu (.sub 64) 52 [.reg 44,.reg 36]),
  (none,.ld .weak (.sp .local) 8 [53] (.disp 40 64 (-8))),
  (none,.ld .weak (.sp .local) 1 [57] (.disp 27 64 1)),
  (none,.alu .mov 58 [.imm 0]),
  (none,.alu (.or 16) 59 [.reg 57,.reg 46]),
  (none,.alu (.and 16) 60 [.reg 59,.imm 255]),
  (none,.alu (.setp .ne 16 true) 61 [.reg 60,.imm 0]),
  (none,.alu (.shl 64) 62 [.reg 52,.imm 16]),
  (none,.alu .mov 63 [.imm 65536]),
  (none,.alu (.mulHi 64 false) 64 [.reg 53,.reg 63]),
  (none,.alu (.add 64) 65 [.reg 64,.reg 62]),
  (none,.alu (.setp .lt 64 false) 66 [.reg 65,.reg 64]),
  (none,.alu .selp 67 [.imm 1,.imm 0,.reg 66]),
  (none,.alu (.mulHi 64 false) 68 [.reg 52,.reg 63]),
  (none,.alu (.add 64) 69 [.reg 68,.reg 67]),
  (none,.alu (.mulHi 64 false) 70 [.reg 53,.reg 58])]

def scaleReads (a b sh sl rh rl gh gl rn rb gn gb sb : Nat) :=
  setupReads a b sh sl rh rl ++ [
    .readPair (.sp .global) 1 (address a 2360) rn rb,
    .read (.sp .global) 8 (address a 2368) gh,
    .read (.sp .global) 8 (address a 2376) gl,
    .readPair (.sp .global) 1 (address a 2384) gn gb,
    .read (.sp .global) 1 (address a 2337) sb]

local macro "setupReadCert " h0:term "," h1:term : tactic => `(tactic| (
  refine Cert.load rfl (Cert.load rfl ?_)
  refine Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl ?_)
  refine Cert.alu [0] ?_ rfl rfl (Cert.alu [0] ?_ rfl rfl ?_)
  · simp [Env.start,TState.set,TState.adv,TState.val,($h0)]
  · simp [Env.start,TState.set,TState.adv,TState.val,($h1)]
  refine Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl (Cert.skip rfl ?_))
  repeat first | refine Cert.alu _ rfl rfl rfl ?_
               | refine Cert.loadPair rfl ?_
               | refine Cert.load rfl ?_))

/-- The bad-input exit is an active path. It writes a zero status and
does not touch the offline buffer. The rejected input's sign is not read. -/
theorem setup_reject_bad (a b sh sl rh rl gh gl rn rb gn gb status : Nat)
    (e : E) (tail : Code)
    (h0 : e.initial 0 = some 0) (h1 : e.initial 1 = some 0)
    (hb : e.code = setupScaleHead ++ tail) (he : e.entry = 0)
    (hend : e.code.drop 3844 = setupStatusTail)
    (ok : ∀ x ∈ scaleReads a b sh sl rh rl gh gl rn rb gn gb 1 ++
       [.read (.sp .param) 8 786432 status, .write32 (address status 0) 0], Access.backed e x) :
    Progress e e.start (scaleReads a b sh sl rh rl gh gl rn rb gn gb 1 ++
       [.read (.sp .param) 8 786432 status, .write32 (address status 0) 0]) := by
  refine prefixCert ?_ hb he ok
  setupReadCert h0,h1
  refine Cert.take rfl ?_
  rw [hb]
  refine Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl
    (Cert.alu _ rfl rfl rfl (Cert.take rfl ?_)))
  rw [hend]
  refine Cert.load rfl (Cert.alu _ rfl rfl rfl (Cert.store32 0 rfl rfl (Cert.stop rfl)))

def scaleValidReads (a b sh sl rh rl gh gl : Nat) :=
  scaleReads a b sh sl rh rl gh gl 0 0 0 0 0 ++
    [.read (.sp .global) 1 (address (add a 2320) 16) 0]

private theorem nz64 {x : Nat} (hx : x < B) (hn : x ≠ 0) :
    AluOp.apply (.setp .ne 64 true) [x,0] = 1 := by
  simp [AluOp.apply,Cmp.on,Cmp.test,toInt]
  unfold B at *
  split_ifs <;> omega

/-- Carry order and cross terms match the inlined squaring instructions. -/
private def squareLow (x y : Nat) := add (mid x y y) (lo y x)
private def squareHigh (x y : Nat) :=
  add (add (add (add (hi x y) (lo x x)) (carry (hi y y) (lo y x))) (hi y x))
    (carry (mid x y y) (lo y x))

private theorem squareWords {x y : Nat} (hx : x < B) (hy : y < B) :
    squareHigh x y = (mag x y * mag x y / B) / B % B ∧
    squareLow x y = (mag x y * mag x y / B) % B := by
  have prod : mag x y * mag x y / B = x*x*B + y*x + y*x + y*y/B := by
    have h : mag x y * mag x y = y*y + B*(x*x*B + y*x + y*x) := by
      unfold mag
      ring
    rw [h,Nat.add_mul_div_left _ _ (by decide),Nat.add_comm]
  have hm : mid x y y < B := Nat.mod_lt _ (by decide : 0 < B)
  have ht : hi y y < B := by
    rw [high hy hy]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.mul_lt_mul_of_lt_of_lt hy hy)
  have hl : lo y x < B := Nat.mod_lt _ (by decide : 0 < B)
  rw [squareHigh,squareLow,carry_eq ht hl,carry_eq hm hl,mid,
    high hx hy,high hy hx,high hy hy,prod,Nat.mul_comm x y]
  simp only [add,lo,AluOp.apply,B]
  constructor <;> omega

def scaleSquared (a b sh sl rh rl gh gl : Nat) (s : S) : Prop :=
  let sq := mag sh sl * mag sh sl / B
  s.pc = 75 ∧ s.regs 4 = some b ∧ s.regs 5 = some a ∧
  s.regs 11 = some sh ∧ s.regs 12 = some sl ∧ s.regs 13 = some rh ∧
  s.regs 14 = some rl ∧ s.regs 17 = some gh ∧ s.regs 18 = some gl ∧
  s.regs 59 = some (sq / B % B) ∧ s.regs 56 = some (sq % B)

local macro "validWidth " hi:term "," lo:term "," fits:term "," fitl:term "," pos:term "," code:term :
    tactic => `(tactic| (
  by_cases h : $hi = 0
  case' pos =>
    have nz := nz64 $fitl (Or.resolve_left $pos (by exact fun hne => hne h))
    have hz : AluOp.apply (.setp .ne 64 true) [$hi,0] = 0 := by rw [h]; rfl
    refine Cert.skip (congrArg some hz) ?_
    refine Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl ?_)
    repeat refine Cert.alu _ rfl rfl rfl ?_
    refine Cert.skip ?_ ?_
    · change some (AluOp.apply (.setp .eq 16 true)
        [sel 1 0 (AluOp.apply (.setp .ne 64 true) [$lo,0]),0]) = some 0
      rw [nz]
      rfl
  case' neg =>
    refine Cert.take (congrArg some (nz64 $fits h)) ?_
    rw [($code)]
    repeat refine Cert.alu _ rfl rfl rfl ?_
    refine Cert.skip rfl ?_))

set_option maxHeartbeats 6500000 in
/-- For positive widths, including widths below one, check the two
vector loads and all gates, then compute the first Q64.64 square. -/
theorem setup_scale_square (a b sh sl rh rl gh gl : Nat) (e : E) (tail : Code)
    (hs : sh ≠ 0 ∨ sl ≠ 0) (hr : rh ≠ 0 ∨ rl ≠ 0) (hg : gh ≠ 0 ∨ gl ≠ 0)
    (h0 : e.initial 0 = some 0) (h1 : e.initial 1 = some 0)
    (hb : e.code = setupScaleHead ++ tail) (he : e.entry = 0)
    (ok : ∀ x ∈ scaleValidReads a b sh sl rh rl gh gl, Access.backed e x) :
    Path e (boundary (scaleSquared a b sh sl rh rl gh gl)) e.start
      (scaleValidReads a b sh sl rh rl gh gl) := by
  have hsh : sh < B := (ok (.read (.sp .global) 8 (address a 2320) sh)
    (by simp [scaleValidReads,scaleReads,setupReads])).1
  have hsl : sl < B := (ok (.read (.sp .global) 8 (address a 2328) sl)
    (by simp [scaleValidReads,scaleReads,setupReads])).1
  have hrh : rh < B := (ok (.read (.sp .global) 8 (address a 2344) rh)
    (by simp [scaleValidReads,scaleReads,setupReads])).1
  have hrl : rl < B := (ok (.read (.sp .global) 8 (address a 2352) rl)
    (by simp [scaleValidReads,scaleReads,setupReads])).1
  have hgh : gh < B := (ok (.read (.sp .global) 8 (address a 2368) gh)
    (by simp [scaleValidReads,scaleReads])).1
  have hgl : gl < B := (ok (.read (.sp .global) 8 (address a 2376) gl)
    (by simp [scaleValidReads,scaleReads])).1
  refine prefixCert ?_ hb he ok
  setupReadCert h0,h1
  refine Cert.skip rfl (Cert.load rfl (Cert.alu _ rfl rfl rfl (Cert.skip rfl ?_)))
  repeat refine Cert.alu _ rfl rfl rfl ?_
  validWidth sh,sl,hsh,hsl,hs,hb
  all_goals
    repeat refine Cert.alu _ rfl rfl rfl ?_
    refine Cert.skip rfl ?_
    repeat refine Cert.alu _ rfl rfl rfl ?_
    validWidth rh,rl,hrh,hrl,hr,hb
  all_goals
    repeat refine Cert.alu _ rfl rfl rfl ?_
    refine Cert.skip rfl ?_
    repeat refine Cert.alu _ rfl rfl rfl ?_
    validWidth gh,gl,hgh,hgl,hg,hb
  all_goals
    iterate 15 refine Cert.alu _ rfl rfl rfl ?_
    refine Cert.reached (Or.inl ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      congrArg some (squareWords hsh hsl).1,congrArg some (squareWords hsh hsl).2⟩)
    first | rfl | change e.entry + 75 = 75; rw [he]

/-- The local grid initialization has twelve stores. The five subsequent
loads fetch the matching words and bytes for iteration zero. -/
def gridTrace : List Access := [
  .localWord 2365608 0, .localWord 2365616 65536, .localPair 1 2365624 0 0,
  .localWord 2365544 0, .localWord 2365560 0, .localWord 2365568 0,
  .localPair 1 2365576 0 0, .localWord 2365584 1, .localWord 2365592 0,
  .localPair 1 2365600 0 0, .localWord 2365552 281474976710656,
  .localWord 2365536 48,
  .read (.sp .local) 8 2365552 281474976710656, .readPair (.sp .local) 1 2365576 0 0,
  .read (.sp .local) 8 2365560 0, .read (.sp .local) 8 2365568 0,
  .read (.sp .local) 1 2365625 0]

def gridPoint (i size : Nat) (s : S) : Prop :=
  s.pc = 89 ∧ s.regs 20 = some i ∧ s.regs 22 = some (i*size%B) ∧
  s.regs 24 = some 2365608 ∧ s.regs 25 = some 0 ∧ s.regs 34 = some (2^48) ∧
  s.regs 36 = some 0 ∧ s.regs 52 = some 0 ∧ s.regs 53 = some 0 ∧
  s.regs 61 = some 0 ∧ s.regs 65 = some 0 ∧ s.regs 69 = some 0

local macro "gridStep" : tactic => `(tactic| (
  first
    | refine Cert.alu _ rfl rfl rfl ?_
    | refine Cert.localWord 0 rfl rfl ?_
    | refine Cert.localPair 0 0 rfl rfl rfl ?_
    | refine Cert.load rfl ?_
    | refine Cert.loadPair rfl ?_))

theorem sample_grid (a b w coins size count draw dim c t : Nat) (e : E) (tail : Code)
    (hc : c < 2^32) (hd : dim < 2^32) (ht : t < 2^32)
    (hn : c*dim+t < count)
    (h0 : e.initial 0 = some c) (h1 : e.initial 1 = some dim) (h2 : e.initial 2 = some t)
    (hb : e.code = sampleGridHead ++ tail) (he : e.entry = 0)
    (ok : ∀ x ∈ sampleArgs a b w coins size count draw ++ gridTrace, Access.backed e x) :
    Path e (boundary (gridPoint (c*dim+t) size)) e.start
      (sampleArgs a b w coins size count draw ++ gridTrace) := by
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
  repeat gridStep
  refine Cert.alu [c] ?_ rfl rfl (Cert.alu [dim] ?_ rfl rfl
    (Cert.alu _ rfl rfl rfl (Cert.alu [t] ?_ rfl rfl ?_)))
  · simp [Env.start, TState.set, TState.adv, TState.val, h0]
  · simp [Env.start, TState.set, TState.adv, TState.val, h1]
  · simp [Env.start, TState.set, TState.adv, TState.val, h2]
  repeat gridStep
  refine Cert.skip (congrArg some active) ?_
  repeat gridStep
  refine Cert.localWord 65536 rfl rfl ?_
  repeat gridStep
  refine Cert.localWord 1 rfl rfl ?_
  repeat gridStep
  refine Cert.localWord 281474976710656 rfl rfl ?_
  repeat gridStep
  refine Cert.localWord 48 rfl rfl ?_
  repeat gridStep
  refine Cert.take rfl ?_
  rw [hb]
  repeat gridStep
  refine Cert.goto ?_
  rw [hb]
  iterate 13 gridStep
  refine Cert.reached (Or.inl ⟨rfl,congrArg some idx,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)
  change some (sampleIndex c dim t * size % B) = _
  rw [idx]

#print axioms setup_reject_bad
#print axioms setup_scale_square
#print axioms sample_grid

/-- Fixed front-end layout of the production sampler entry. -/
def sampleLayout : Vars :=
  let entry := "_Z14preimageKernelPKN6explut3pre7SamplerILm4ELm3ELm2ELm2ELi2ELi8EE5InputEPKNS2_7OfflineEPKmSA_mmPNS2_4DrawEPi"
  ⟨((List.range 8).map fun i =>
    ⟨entry ++ "_param_" ++ toString i,.param,262144*(i+1),8,8,[]⟩) ++
    [⟨"__local_depot1",.local,2359296,8448,16,[]⟩]⟩

/-- Addresses and little-endian component bytes in one local instruction. -/
def depotBytes (a k : Nat) (vs : List Nat) : List (Nat × Nat) :=
  vs.zipIdx.flatMap fun (v,i) =>
    (List.range k).map fun j => (a + i*k + j, bits v (8*j) 8)

/-- Start with no initialized local bytes. Newer writes take precedence. -/
def depotReplay : List (Nat × Nat) → List Access → Bool
  | _, [] => true
  | m, .localWord a x :: xs => depotReplay (depotBytes a 8 [x] ++ m) xs
  | m, .localPair k a x y :: xs => depotReplay (depotBytes a k [x,y] ++ m) xs
  | m, .read (.sp .local) k a x :: xs =>
      (depotBytes a k [x]).all (fun (p,b) => m.lookup p == some b) && depotReplay m xs
  | m, .readPair (.sp .local) k a x y :: xs =>
      (depotBytes a k [x,y]).all (fun (p,b) => m.lookup p == some b) && depotReplay m xs
  | _, _ => false

def depotWord (c t a k : Nat) : List Loc :=
  (List.range k).map fun j => .byte "__local_depot1" (some (c,some t)) (a+j-2359296)

def depotResolved (e : E) (c t : Nat) : Access → Prop
  | .localWord a _ =>
      e.elems (.sp .local) 8 1 a = some [depotWord c t a 8]
  | .read (.sp .local) k a _ =>
      e.elems (.sp .local) k 1 a = some [depotWord c t a k]
  | .localPair k a _ _ | .readPair (.sp .local) k a _ _ =>
      e.elems (.sp .local) k 2 a = some [depotWord c t a k,depotWord c t (a+k) k]
  | _ => False

private def depotOnly : Vars := ⟨[⟨"__local_depot1",.local,2359296,8448,16,[]⟩]⟩

private theorem localLocate (l : KLaunch) (d : KDecoded) (hv : d.V = sampleLayout)
    (c t k a : Nat) :
    (l.env d c t).locate (.sp .local) k a = depotOnly.locate c t .local k a := by
  change (d.vars l.dyn).locate c t .local k a = _
  have layout : ((d.vars l.dyn).vars.filter (·.space == .local)) =
      depotOnly.vars.filter (·.space == .local) := by
    rw [KDecoded.vars,hv]
    simp [sampleLayout,depotOnly,List.range_succ]
  unfold Vars.locate
  rw [layout]

set_option maxHeartbeats 4000000 in
theorem grid_local (l : KLaunch) (d : KDecoded) (hv : d.V = sampleLayout) (c t : Nat) :
    depotReplay [] gridTrace = true ∧
    ∀ a ∈ gridTrace, a.backed (l.env d c t) ∧ depotResolved (l.env d c t) c t a := by
  constructor
  · decide +kernel
  intro a ha
  have he := localLocate l d hv c t
  simp only [gridTrace,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [Access.backed,depotResolved,Env.elems,he]
    refine ⟨?_,rfl⟩
    first
      | exact ⟨_,rfl⟩
      | exact ⟨_,_,rfl⟩
      | exact ⟨by decide,_,rfl⟩
      | exact ⟨by decide,by decide,_,_,rfl⟩

def depotFootprint (e : E) : Access → List Loc
  | .localWord a _ => locations e (.sp .local) 8 a
  | .read (.sp .local) k a _ => locations e (.sp .local) k a
  | .localPair k a _ _ | .readPair (.sp .local) k a _ _ =>
      (pairLocations e (.sp .local) k a).flatten
  | _ => []

private theorem depot_owner {e c t x u} (h : depotResolved e c t x)
    (hu : u ∈ depotFootprint e x) :
    ∃ j, u = Loc.byte "__local_depot1" (some (c,some t)) j := by
  unfold depotResolved at h
  split at h <;> try contradiction
  all_goals
    simp [depotFootprint,locations,pairLocations,h,depotWord] at hu
    first
      | rcases hu with ⟨_,_,h'⟩|⟨_,_,h'⟩ <;> exact ⟨_,h'.symm⟩
      | obtain ⟨_,_,h'⟩ := hu; exact ⟨_,h'.symm⟩

/-- Different CTAs and different lanes of one CTA cannot alias even
when issuing exactly the same numerical local addresses. -/
theorem grid_disjoint (l : KLaunch) (d : KDecoded) (hv : d.V = sampleLayout)
    {c t c' t' : Nat} (hne : (c,t) ≠ (c',t')) :
    List.Disjoint (gridTrace.flatMap (depotFootprint (l.env d c t)))
      (gridTrace.flatMap (depotFootprint (l.env d c' t'))) := by
  intro u hu hu'
  obtain ⟨a,ha,ha'⟩ := List.mem_flatMap.mp hu
  obtain ⟨b,hb,hb'⟩ := List.mem_flatMap.mp hu'
  obtain ⟨i,hi⟩ := depot_owner ((grid_local l d hv c t).2 a ha).2 ha'
  obtain ⟨j,hj⟩ := depot_owner ((grid_local l d hv c' t').2 b hb).2 hb'
  have h := hi.symm.trans hj
  simp only [Loc.byte.injEq,Option.some.injEq,Prod.mk.injEq] at h
  exact hne (Prod.ext h.2.1.1 h.2.1.2)

/-- Every active sampler lane reaches the first grid computation with
its thread-local reads backed directly by the earlier local writes. -/
theorem sample_grid_launch (l : KLaunch) (d : KDecoded) (hv : d.V = sampleLayout)
    (hs : d.sregs = [.ctaid .x,.ntid .x,.tid .x]) (tail : Code)
    (hb : d.body = sampleGridHead ++ tail)
    (a b w coins size count draw c t : Nat)
    (hc : c < l.grid.1) (ht : t < l.block.1)
    (gc : l.grid.1 < 2^32) (gd : l.block.1 < 2^32)
    (hn : c*l.block.1+t < count)
    (ok : ∀ x ∈ sampleArgs a b w coins size count draw, Access.backed (l.env d c t) x) :
    let e := l.env d c t
    depotReplay [] gridTrace = true ∧
      Path e (boundary (gridPoint (c*l.block.1+t) size)) e.start
        (sampleArgs a b w coins size count draw ++ gridTrace) := by
  obtain ⟨reads,localOK⟩ := grid_local l d hv c t
  refine ⟨reads,sample_grid _ _ _ _ _ _ _ _ _ _ _ tail (hc.trans gc) gd (ht.trans gd)
    hn ?_ ?_ ?_ hb rfl ?_⟩
  · simp [KLaunch.env,threadEnv,hs,sregOf,coord,pos,Nat.mod_eq_of_lt hc]
  · simp [KLaunch.env,threadEnv,hs,sregOf,coord,pos]
  · simp [KLaunch.env,threadEnv,hs,sregOf,coord,pos,Nat.mod_eq_of_lt ht]
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact ok _ h
    · exact (localOK _ h).1

#print axioms grid_local
#print axioms grid_disjoint
#print axioms sample_grid_launch

/-- The seven values consumed before the loop are the actual arguments'
little-endian bytes. The eighth argument is the status pointer. -/
def sampleArgInput (l : KLaunch) (d : KDecoded) (c t : Nat) : Access → Prop
  | .read (.sp .param) 8 a x =>
      ∃ ls, (l.env d c t).elems (.sp .param) 8 1 a = some [ls] ∧
        ls.map (l.init d) = (List.range 8).map (fun j => Val.num (bits x (8*j) 8))
  | _ => False

private def paramBytes (i : Nat) :=
  (List.range 8).map (Loc.byte (sampleLayout.vars[i]?.getD default).name none)

private theorem sampleArgsLocate (l : KLaunch) (d : KDecoded) (hv : d.V = sampleLayout)
    (c t k a : Nat) :
    (l.env d c t).locate (.sp .param) k a = sampleLayout.locate 0 0 .param k a := by
  change (d.vars l.dyn).locate c t .param k a = _
  have layout : ((d.vars l.dyn).vars.filter (·.space == .param)) =
      sampleLayout.vars.filter (·.space == .param) := by
    rw [KDecoded.vars,hv]
    simp [sampleLayout,List.range_succ]
  unfold Vars.locate
  rw [layout]
  simp [sampleLayout,List.range_succ,List.findSome?]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem sample_grid_from_args (l : KLaunch) (d : KDecoded) (hv : d.V = sampleLayout)
    (hs : d.sregs = [.ctaid .x,.ntid .x,.tid .x]) (tail : Code)
    (hb : d.body = sampleGridHead ++ tail)
    (a b w coins size count draw status c t : Nat)
    (args : l.args = [a,b,w,coins,size,count,draw,status])
    (fit : ∀ x ∈ l.args, x < B)
    (hc : c < l.grid.1) (ht : t < l.block.1)
    (gc : l.grid.1 < 2^32) (gd : l.block.1 < 2^32)
    (hn : c*l.block.1+t < count) :
    let e := l.env d c t
    (∀ x ∈ sampleArgs a b w coins size count draw, sampleArgInput l d c t x) ∧
    depotReplay [] gridTrace = true ∧
      Path e (boundary (gridPoint (c*l.block.1+t) size)) e.start
        (sampleArgs a b w coins size count draw ++ gridTrace) := by
  have input : ∀ x ∈ sampleArgs a b w coins size count draw,
      Access.backed (l.env d c t) x ∧ sampleArgInput l d c t x := by
    have hloc := sampleArgsLocate l d hv c t
    intro x hx
    change x ∈ [Access.read (.sp .param) 8 262144 a, .read (.sp .param) 8 524288 b,
      .read (.sp .param) 8 786432 w, .read (.sp .param) 8 1048576 coins,
      .read (.sp .param) 8 1310720 size, .read (.sp .param) 8 1572864 count,
      .read (.sp .param) 8 1835008 draw] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨⟨fit _ (by simp [args]),paramBytes 0,?_⟩,paramBytes 0,?_,?_⟩
      · simp only [Env.elems,hloc]; decide +kernel
      · simp only [Env.elems,hloc]; decide +kernel
      · simp only [KLaunch.init,KDecoded.params,hv,args]; rfl
    · refine ⟨⟨fit _ (by simp [args]),paramBytes 1,?_⟩,paramBytes 1,?_,?_⟩
      · simp only [Env.elems,hloc]; decide +kernel
      · simp only [Env.elems,hloc]; decide +kernel
      · simp only [KLaunch.init,KDecoded.params,hv,args]; rfl
    · refine ⟨⟨fit _ (by simp [args]),paramBytes 2,?_⟩,paramBytes 2,?_,?_⟩
      · simp only [Env.elems,hloc]; decide +kernel
      · simp only [Env.elems,hloc]; decide +kernel
      · simp only [KLaunch.init,KDecoded.params,hv,args]; rfl
    · refine ⟨⟨fit _ (by simp [args]),paramBytes 3,?_⟩,paramBytes 3,?_,?_⟩
      · simp only [Env.elems,hloc]; decide +kernel
      · simp only [Env.elems,hloc]; decide +kernel
      · simp only [KLaunch.init,KDecoded.params,hv,args]; rfl
    · refine ⟨⟨fit _ (by simp [args]),paramBytes 4,?_⟩,paramBytes 4,?_,?_⟩
      · simp only [Env.elems,hloc]; decide +kernel
      · simp only [Env.elems,hloc]; decide +kernel
      · simp only [KLaunch.init,KDecoded.params,hv,args]; rfl
    · refine ⟨⟨fit _ (by simp [args]),paramBytes 5,?_⟩,paramBytes 5,?_,?_⟩
      · simp only [Env.elems,hloc]; decide +kernel
      · simp only [Env.elems,hloc]; decide +kernel
      · simp only [KLaunch.init,KDecoded.params,hv,args]; rfl
    · refine ⟨⟨fit _ (by simp [args]),paramBytes 6,?_⟩,paramBytes 6,?_,?_⟩
      · simp only [Env.elems,hloc]; decide +kernel
      · simp only [Env.elems,hloc]; decide +kernel
      · simp only [KLaunch.init,KDecoded.params,hv,args]; rfl
  exact ⟨fun x hx => (input x hx).2,
    sample_grid_launch l d hv hs tail hb a b w coins size count draw c t hc ht gc gd hn
      (fun x hx => (input x hx).1)⟩

#print axioms sample_grid_from_args
end ExpLUT
