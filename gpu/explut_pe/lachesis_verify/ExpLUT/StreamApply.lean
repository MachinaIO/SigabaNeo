import ExpLUT.StreamFlag
import ExpLUT.Kernels
import ExpLUT.PEGrid

/-! Active rejection paths in ApplyTile and RoundTile. The suffix accepts even a previously set flag. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def applyGuard (n fail : Nat) : Code := [
  (none,.alu .mov 3 [.imm 262144]),
  (none,.ld .weak (.sp .param) 8 [4] (.imm 524288)),
  (none,.alu .mov 5 [.reg 0]), (none,.alu .mov 6 [.reg 1]),
  (none,.alu (.mulWide 32 false) 7 [.reg 5,.reg 6]), (none,.alu .mov 8 [.reg 2]),
  (none,.alu (.cvt 64 32 false) 9 [.reg 8]),
  (none,.alu (.add 64) 10 [.reg 7,.reg 9]),
  (none,.alu (.setp .ge 64 false) 11 [.reg 10,.reg 4]), (some (11,true),.bra (fail+3)),
  (none,.alu (.add 64) 12 [.reg 3,.imm 120]),
  (none,.ld .weak (.sp .param) 8 [13] (.disp 3 64 120)),
  (none,.alu (.setp .gt 64 false) 14 [.reg 13,.imm (n-1)]), (some (14,true),.bra fail),
  (none,.alu .mov 15 [.imm n]), (none,.alu (.sub 64) 16 [.reg 15,.reg 13]),
  (none,.alu (.setp .le 64 false) 17 [.reg 16,.reg 10]), (some (17,true),.bra fail)]

def applyFailure (r : Nat) : Code := [
  (none,.ld .weak (.sp .param) 8 [r] (.imm 786432)),
  (none,.alu .mov (r+1) [.reg r]),
  (none,.atom exchange (.sp .global) 4 .exch (r+2) (.disp (r+1) 64 0) [.imm 1]),
  (none,.exit),(none,.exit)]

def applyParams (count first flag : Nat) : List Access :=
  [.read (.sp .param) 8 524288 count,.read (.sp .param) 8 262264 first,
   .read (.sp .param) 8 786432 flag]

private theorem path_tail {e : E} {inv : S → Prop} {s : S} {tr : List Access}
    {suffix : List (StepOut Loc)}
    (path : Path e (boundary inv) s tr)
    (tail : ∀ t, t.fault = false → inv t →
      ∃ u, Run e t suffix u ∧ u.pc = e.code.length ∧ u.fault = false) :
    ∃ rs u, Run e s (rs ++ suffix) u ∧ u.pc = e.code.length ∧ u.fault = false ∧
      (∀ r ∈ rs, r = quiet ∨ ∃ a ∈ tr, r = Access.record e a) := by
  generalize cut : boundary inv = c at path
  induction path with
  | reached hf h =>
    subst c
    obtain ⟨u,run,pc,ok⟩ := tail _ hf (h.resolve_right (by simp [hf]))
    exact ⟨[],u,run,pc,ok,by simp⟩
  | @stop s t closed =>
    have impossible : boundary inv {s with fault := true} := .inr rfl
    rw [cut,closed] at impossible
    contradiction
  | jump _ v _ _ ih | silent _ v _ _ _ ih =>
    obtain ⟨rs,u,run,pc,ok,all⟩ := ih
    exact ⟨quiet::rs,u,⟨_,v,run⟩,pc,ok,fun r hr =>
      (List.mem_cons.mp hr).elim Or.inl (all r)⟩
  | @access s t tr a _ v _ _ _ ih =>
    obtain ⟨rs,u,run,pc,ok,all⟩ := ih
    refine ⟨Access.record e a::rs,u,⟨_,v,run⟩,pc,ok,?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with eq|mem
    · exact .inr ⟨a,.head _,eq⟩
    rcases all r mem with h|⟨a,ha,eq⟩
    · exact .inl h
    exact .inr ⟨a,.tail _ ha,eq⟩

private def streamIdx (c dim t : Nat) :=
  add (AluOp.apply (.mulWide 32 false) [c,dim]) (AluOp.apply (.cvt 64 32 false) [t])

private theorem streamActive {c dim t count : Nat}
    (hc : c < 2^32) (hd : dim < 2^32) (ht : t < 2^32)
    (active : c*dim+t < count) (hn : count < B) :
    streamIdx c dim t = c*dim+t ∧
    AluOp.apply (.setp .ge 64 false) [streamIdx c dim t,count] = 0 := by
  have hi := active.trans hn
  let idx := add (AluOp.apply (.mulWide 32 false) [c,dim]) (AluOp.apply (.cvt 64 32 false) [t])
  have idxEq : idx = c*dim+t := by
    have hw : AluOp.apply (.mulWide 32 false) [c,dim] = c*dim := by
      simp only [AluOp.apply,product,Bool.false_eq_true,ite_false,
        Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hd,ofInt]
      norm_cast
      exact Nat.mod_eq_of_lt (by unfold B at hi; omega)
    have ht' : AluOp.apply (.cvt 64 32 false) [t] = t := by
      change t % 2^32 % B = t
      rw [Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt (by omega)]
    unfold idx
    rw [hw,ht']
    exact Nat.mod_eq_of_lt hi
  have go : AluOp.apply (.setp .ge 64 false) [idx,count] = 0 := by
    rw [idxEq]
    simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,
      Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hn]
    simp
    exact_mod_cast active
  exact ⟨idxEq,go⟩

/-- The only global effect on either out-of-range path is the shared RMW.
The source guard tests first against N before subtracting it from N. -/
theorem apply_tile_reject (e : E) (n fail r c dim t count first flag k p old : Nat)
    (size : 0 < n ∧ n < B) (hc : c < 2^32) (hd : dim < 2^32) (ht : t < 2^32)
    (active : c*dim+t < count) (bad : n ≤ first + (c*dim+t)) (ho : old < 2^32)
    (h0 : e.initial 0 = some c) (h1 : e.initial 1 = some dim) (h2 : e.initial 2 = some t)
    (he : e.entry = 0) (head : e.code.take 18 = applyGuard n fail)
    (endCode : e.code.drop fail = applyFailure r)
    (back : ∀ a ∈ applyParams count first flag, Access.backed e a)
    (bytes : e.bytes (.sp .global) 4 4 flag = some (flagLocs k p)) :
    ∃ rs u, Run e e.start (rs ++ [flagRecord k p old,done]) u ∧
      u.pc = e.code.length ∧ u.fault = false ∧
      (∀ x ∈ rs, x = quiet ∨ ∃ a ∈ applyParams count first flag, x = Access.record e a) := by
  have hn : count < B := (back _ (.head _)).1
  have hf : first < B := (back _ (.tail _ (.head _))).1
  have flagFit : flag < B := (back _ (.tail _ (.tail _ (.head _)))).1
  have go := (streamActive hc hd ht active hn).2
  have hi := active.trans hn
  let idx := streamIdx c dim t
  have idxEq : idx = c*dim+t := (streamActive hc hd ht active hn).1
  let inv : S → Prop := fun s => s.pc = fail+2 ∧ s.regs (r+1) = some flag
  apply path_tail (inv := inv)
  · have code : e.code = applyGuard n fail ++ e.code.drop 18 := by
      rw [← head,List.take_append_drop]
    refine prefixCert ?_ code he back
    refine Cert.alu _ rfl rfl rfl (Cert.load rfl ?_)
    refine Cert.alu [c] ?_ rfl rfl (Cert.alu [dim] ?_ rfl rfl
      (Cert.alu _ rfl rfl rfl (Cert.alu [t] ?_ rfl rfl ?_)))
    · simp [Env.start,TState.set,TState.adv,TState.val,h0]
    · simp [Env.start,TState.set,TState.adv,TState.val,h1]
    · simp [Env.start,TState.set,TState.adv,TState.val,h2]
    refine Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl
      (Cert.alu _ rfl rfl rfl (Cert.skip (congrArg some go) ?_)))
    refine Cert.alu _ rfl rfl rfl (Cert.load rfl (Cert.alu _ rfl rfl rfl ?_))
    have small : n-1 < B := by omega
    by_cases outside : n ≤ first
    · have jump : AluOp.apply (.setp .gt 64 false) [first,n-1] = 1 := by
        simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,
          Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt small]
        simp
        omega
      refine Cert.take (congrArg some jump) ?_
      rw [endCode]
      refine Cert.load rfl (Cert.alu [flag] ?_ rfl rfl (Cert.reached (.inl ⟨rfl,?_⟩)))
      · simp [TState.adv,TState.val,TState.set]
      · simp [TState.adv,TState.set,AluOp.apply]
    · have skip : AluOp.apply (.setp .gt 64 false) [first,n-1] = 0 := by
        simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,
          Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt small]
        simp
        omega
      have jump : AluOp.apply (.setp .le 64 false) [sub n first,idx] = 1 := by
        have subEq : sub n first = n-first := by
          change ofInt 64 ((n:Int)-first) = _
          rw [←Nat.cast_sub (by omega : first ≤ n)]
          simp only [ofInt]
          norm_cast
          exact Nat.mod_eq_of_lt (by unfold B at size; omega)
        rw [subEq,idxEq]
        simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,
          Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (show n-first < B by omega)]
        simp
        omega
      refine Cert.skip (congrArg some skip) (Cert.alu _ rfl rfl rfl
        (Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl (Cert.take (congrArg some jump) ?_))))
      rw [endCode]
      refine Cert.load rfl (Cert.alu [flag] ?_ rfl rfl (Cert.reached (.inl ⟨rfl,?_⟩)))
      · simp [TState.adv,TState.val,TState.set]
      · simp [TState.adv,TState.set,AluOp.apply]
  · intro s ok hs
    obtain ⟨pc,reg⟩ := hs
    have addr : s.val e (.disp (r+1) 64 0) = some flag := by
      simp [TState.val,reg,ofInt]
      norm_cast
      exact Nat.mod_eq_of_lt flagFit
    have at2 : e.code[s.pc]? = (applyFailure r)[2]? := by
      rw [pc,Nat.add_comm,←endCode,List.getElem?_drop,Nat.add_comm]
    have at3 : e.code[s.pc+1]? = (applyFailure r)[3]? := by
      rw [pc,←endCode,List.getElem?_drop]
    have tail := stream_exchange_exit e s (r+2) k p flag old (.disp (r+1) 64 0)
      at2 at3 addr bytes ok ho
    exact ⟨_,tail.1,rfl,tail.2.2.2.2⟩

def roundGuard : Code := [
  (none,.alu .mov 3 [.imm 1048576]),
  (none,.ld .weak (.sp .param) 1 [4,5,6,7] (.imm 262184)),
  (none,.ld .weak (.sp .param) 8 [8] (.imm 524288)),
  (none,.ld .weak (.sp .param) 8 [9] (.imm 786432)),
  (none,.ld .weak (.sp .param) 8 [10] (.imm 262192)),
  (none,.ld .weak (.sp .param) 8 [11] (.imm 262176)),
  (none,.ld .weak (.sp .param) 8 [12] (.imm 262168)),
  (none,.ld .weak (.sp .param) 8 [13] (.imm 262160)),
  (none,.ld .weak (.sp .param) 8 [14] (.imm 262152)),
  (none,.ld .weak (.sp .param) 8 [15] (.imm 262144)),
  (none,.alu (.add 64) 16 [.reg 3,.imm 0]),
  (none,.alu .mov 17 [.reg 0]),(none,.alu .mov 18 [.reg 1]),
  (none,.alu (.mulWide 32 false) 19 [.reg 17,.reg 18]),
  (none,.alu .mov 20 [.reg 2]),(none,.alu (.cvt 64 32 false) 21 [.reg 20]),
  (none,.alu (.add 64) 22 [.reg 19,.reg 21]),
  (none,.alu (.setp .ge 64 false) 23 [.reg 22,.reg 8]),(some (23,true),.bra 508),
  (none,.alu .mov 24 [.reg 15]),
  (none,.alu (.mulLo 64) 25 [.reg 22,.imm 48]),
  (none,.alu (.add 64) 26 [.reg 24,.reg 25]),
  (none,.ld .weak (.sp .global) 8 [27] (.disp 26 64 0)),
  (none,.ld .weak (.sp .global) 8 [28] (.disp 26 64 8)),
  (none,.ld .weak (.sp .global) 1 [29,30] (.disp 26 64 16)),
  (none,.alu (.setp .ne 16 true) 31 [.reg 30,.imm 0]),
  (none,.alu (.setp .gt 64 false) 32 [.reg 27,.imm (2^60-1)]),
  (none,.alu (.or 1) 33 [.reg 32,.reg 31]),
  (none,.alu .mov 34 [.imm 1]), (some (33,true),.bra 504)]

def roundFailure : Code := [
  (none,.alu (.not 1) 377 [.reg 34]),(some (377,true),.bra 508),
  (none,.alu .mov 378 [.reg 9]),
  (none,.atom exchange (.sp .global) 4 .exch 379 (.disp 378 64 0) [.imm 1]),
  (none,.exit),(none,.exit)]

def roundReads (args : Nat → Nat) (i hi low sign : Nat) : List Access :=
  let a := add (args 262144) (lo i 48)
  [524288,786432,262192,262176,262168,262160,262152,262144].map
    (fun x => Access.read (.sp .param) 8 x (args x)) ++
      [.read (.sp .global) 8 (address a 0) hi,.read (.sp .global) 8 (address a 8) low,
       .readPair (.sp .global) 1 (address a 16) sign 1]

/-- A set error byte on the real part skips table construction and the
tape. No other global locations are required, apart from the flag. -/
theorem round_tile_bad_center (e : E) (args : Nat → Nat) (c dim t high low sign k p old : Nat)
    (hc : c < 2^32) (hd : dim < 2^32) (ht : t < 2^32)
    (active : c*dim+t < args 524288) (ho : old < 2^32)
    (h0 : e.initial 0 = some c) (h1 : e.initial 1 = some dim) (h2 : e.initial 2 = some t)
    (he : e.entry = 0) (head : e.code.take 30 = roundGuard)
    (endCode : e.code.drop 504 = roundFailure)
    (quad : (PEPrep.quad 262184).backed e args)
    (back : ∀ a ∈ roundReads args (c*dim+t) high low sign, Access.backed e a)
    (bytes : e.bytes (.sp .global) 4 4 (args 786432) = some (flagLocs k p)) :
    ∃ rs u, Run e e.start (quiet :: (PEPrep.quad 262184).record e args ::
        (rs ++ [flagRecord k p old,done])) u ∧
      u.pc = e.code.length ∧ u.fault = false ∧
      (∀ x ∈ rs, x = quiet ∨ ∃ a ∈ roundReads args (c*dim+t) high low sign, x = Access.record e a) := by
  have hn : args 524288 < B := (back _ (.head _)).1
  have hf : args 786432 < B := (back _ (.tail _ (.head _))).1
  obtain ⟨idx,go⟩ := streamActive hc hd ht active hn
  have code : e.code = roundGuard ++ e.code.drop 30 := by rw [←head,List.take_append_drop]
  let s := (e.start.set 3 1048576).adv
  let u := ((((s.set 4 (args 262184)).set 5 (args 262185)).set 6 (args 262186)).set 7 (args 262187)).adv
  have v : Valid e e.start quiet s := by
    unfold Valid
    rw [show e.start.pc = 0 from he,code]
    exact ⟨1048576,rfl⟩
  have w : Valid e s ((PEPrep.quad 262184).record e args) u := by
    obtain ⟨ha,hb,hc,hd,x,y,z,t,loc⟩ := quad
    have pc : s.pc = 1 := by change e.entry+1=1; omega
    unfold Valid
    rw [pc,code]
    refine ⟨[(.num (args 262184),args 262184),(.num (args 262185),args 262185),
      (.num (args 262186),args 262186),(.num (args 262187),args 262187)],?_⟩
    simp [step,Guard.eval,Instr.step,loadStep,TState.val,loc,Loaded,
      Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hd,
      PEPrep.record,u,show s.fault=false from rfl]
  let inv : S → Prop := fun s => s.pc = 507 ∧ s.regs 378 = some (args 786432)
  have path : Path e (boundary inv) u (roundReads args (c*dim+t) high low sign) := by
    have drop : e.code.drop u.pc = roundGuard.drop 2 ++ e.code.drop 30 := by
      rw [show u.pc = 2 by change e.entry+2=2; omega]
      exact congrArg (List.drop 2) code
    refine segmentCert ?_ drop rfl back
    repeat refine Cert.load rfl ?_
    refine Cert.alu _ rfl rfl rfl (Cert.alu [c] ?_ rfl rfl (Cert.alu [dim] ?_ rfl rfl
      (Cert.alu _ rfl rfl rfl (Cert.alu [t] ?_ rfl rfl ?_))))
    · simp [u,s,Env.start,TState.set,TState.adv,TState.val,h0]
    · simp [u,s,Env.start,TState.set,TState.adv,TState.val,h1]
    · simp [u,s,Env.start,TState.set,TState.adv,TState.val,h2]
    refine Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl
      (Cert.alu _ rfl rfl rfl (Cert.skip (congrArg some go) ?_)))
    rw [←idx]
    repeat first | refine Cert.alu _ rfl rfl rfl ?_ | refine Cert.load rfl ?_ | refine Cert.loadPair rfl ?_
    have bad : AluOp.apply (.or 1) [AluOp.apply (.setp .gt 64 false) [high,2^60-1],1] = 1 := by
      generalize hx : AluOp.apply (.setp .gt 64 false) [high,2^60-1] = x
      have h : x = 0 ∨ x = 1 := by
        rw [←hx]
        simp only [AluOp.apply]
        cases Cmp.on .gt 64 false high (2^60-1) <;> decide
      rcases h with rfl|rfl <;> rfl
    refine Cert.take (congrArg some bad) ?_
    rw [endCode]
    exact Cert.alu _ rfl rfl rfl (Cert.skip rfl
      (Cert.alu _ rfl rfl rfl (Cert.reached (.inl ⟨rfl,rfl⟩))))
  obtain ⟨rs,z,run,pc,ok,all⟩ := path_tail (suffix := [flagRecord k p old,done]) path (by
    intro a good cut
    obtain ⟨pc,reg⟩ := cut
    have addr : a.val e (.disp 378 64 0) = some (args 786432) := by
      simp [TState.val,reg,ofInt]
      norm_cast
      exact Nat.mod_eq_of_lt hf
    have at3 : e.code[a.pc]? = (roundFailure)[3]? := by
      rw [pc,←endCode,List.getElem?_drop]
    have at4 : e.code[a.pc+1]? = (roundFailure)[4]? := by
      rw [pc,←endCode,List.getElem?_drop]
    have tail := stream_exchange_exit e a 379 k p _ old (.disp 378 64 0) at3 at4 addr bytes good ho
    exact ⟨_,tail.1,rfl,tail.2.2.2.2⟩)
  exact ⟨rs,z,⟨s,v,u,w,run⟩,pc,ok,all⟩

#print axioms apply_tile_reject
#print axioms round_tile_bad_center
end ExpLUT
