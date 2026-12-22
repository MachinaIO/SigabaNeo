import ExpLUT.InitDiv

/-! Exact package, column, shift and live registers after the first split
of the compact companion producer. Includes signed reciprocal divisions,
the modular subtraction package zero minus one, and the select masking it. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Companion

def routeCode (b : Bool) : Code :=
  divide 27 25 (magic b) (shift b) ++ divide 31 30 (magic b) (shift b) ++
    [(none,.alu (.mulLo 32) 35 [.reg 34,.imm (J b)]),
     (none,.alu (.sub 32) 36 [.reg 30,.reg 35])] ++
  divide 37 25 (squareMagic b) (squareShift b) ++
    [(none,.alu (.add 32) 41 [.reg 40,.imm 4294967295]),
     (none,.alu (.setp .lt 32 true) 42 [.reg 25,.imm (2*(J b*J b))]),
     (none,.alu .selp 43 [.imm 0,.reg 41,.reg 42]),
     (none,.alu (.setp .eq 32 true) 44 [.reg 43,.imm 0])]

def routeRegs (b : Bool) (i : Nat) (r : RF) :=
  let u := divRF r 27 i (magic b) (shift b) (i/J b)
  let v := divRF u 31 (i/J b) (magic b) (shift b) (i/J b/J b)
  let z := stamp v 35 [i/J b/J b*J b,slot b i]
  let s := divRF z 37 i (squareMagic b) (squareShift b) (pkg b i)
  stamp s 41 [(pkg b i+4294967295)%2^32,(decide (pkg b i < 2)).toNat,
    route b i,(decide (pkg b i < 2)).toNat]

def entryCode (b : Bool) := routeCode b ++ [(some (44,true),.bra (splitPC b))]

theorem arith {b : Bool} {i : Nat} (hi : i < (mode b).n) :
    AluOp.apply (.mulLo 32) [i/J b/J b,J b] = i/J b/J b*J b ∧
    AluOp.apply (.sub 32) [i/J b,i/J b/J b*J b] = slot b i := by
  have := (size hi).1
  cases b <;> simp [AluOp.apply,slot,J,ofInt] <;> omega

theorem routeTest {b : Bool} {i : Nat} (hi : i < (mode b).n) :
    AluOp.apply (.setp .lt 32 true) [i,2*(J b*J b)] = (decide (pkg b i < 2)).toNat ∧
    AluOp.apply .selp [0,(pkg b i+4294967295)%2^32,(decide (pkg b i < 2)).toNat] = route b i ∧
    AluOp.apply (.setp .eq 32 true) [route b i,0] = (decide (pkg b i < 2)).toNat := by
  obtain ⟨small,pkgBound,_,_,eq,_⟩ := size hi
  refine ⟨?_,?_,?_⟩
  · rw [lt32 (by omega) (by cases b <;> decide)]
    simp only [eq]
  · simp [route,AluOp.apply,Bool.toNat]; split_ifs <;> omega
  · unfold route
    have cases : pkg b i = 0 ∨ pkg b i = 1 ∨ pkg b i = 2 ∨ pkg b i = 3 := by omega
    rcases cases with e|e|e|e <;> rw [e] <;> rfl

theorem routing {b : Bool} {w : World} {r : RF} {i : Nat} (hi : i < (mode b).n)
    (r25 : r 25 = some i) : Block w r (routeCode b) (routeRegs b i r) := by
  have small := (size hi).1
  have sm : i/J b < 7056 := (Nat.div_le_self i _).trans_lt small
  let u := divRF r 27 i (magic b) (shift b) (i/J b)
  let v := divRF u 31 (i/J b) (magic b) (shift b) (i/J b/J b)
  let z := stamp v 35 [i/J b/J b*J b,slot b i]
  let s := divRF z 37 i (squareMagic b) (squareShift b) (pkg b i)
  have head : Block w r (divide 27 25 (magic b) (shift b)) u :=
    divider r25 (divJ b small)
  have next : Block w u (divide 31 30 (magic b) (shift b)) v :=
    divider rfl (divJ b sm)
  have rem : Block w v [(none,.alu (.mulLo 32) 35 [.reg 34,.imm (J b)]),
      (none,.alu (.sub 32) 36 [.reg 30,.reg 35])] z := by
    refine Block.cons (alu [i/J b/J b,J b] _ rfl rfl rfl (arith hi).1) ?_
    exact Block.cons (alu [i/J b,i/J b/J b*J b] _ rfl rfl rfl (arith hi).2) Block.nil
  have more : Block w z (divide 37 25 (squareMagic b) (squareShift b)) s :=
    divider (show z 25 = some i from r25) (divSq b small)
  obtain ⟨cmp,sel,eq⟩ := routeTest hi
  unfold routeCode
  refine (((head.append next).append rem).append more).append ?_
  refine Block.cons (alu [pkg b i,4294967295] ((pkg b i+4294967295)%2^32) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [i,2*(J b*J b)] _ ?_ rfl rfl cmp) ?_
  · change (do let x ← r 25; pure [x,2*(J b*J b)] : Option (List Nat)) = _
    simp [r25]
  refine Block.cons (alu [0,(pkg b i+4294967295)%2^32,(decide (pkg b i < 2)).toNat]
    (route b i) rfl rfl rfl sel) ?_
  exact Block.cons (alu [route b i,0] _ rfl rfl rfl eq) Block.nil

def pc (b : Bool) (i : Nat) := if pkg b i < 2 then splitPC b else 44

def Ready (b : Bool) (p : Args) (i : Nat) (r : RF) :=
  r 25 = some i ∧ r 36 = some (slot b i) ∧ r 40 = some (pkg b i) ∧
  r 43 = some (route b i) ∧ r 19 = some p.cfg ∧ r 20 = some p.pk ∧ r 21 = some p.third ∧
  r 5 = some p.fourth

theorem entry {b : Bool} {p : Args} {i : Nat} {w : World} {f : Replay.Frame}
    (code : Segment w.e.code 25 (entryCode b)) (live : (mode b).Entry p i w f)
    (hi : i < (mode b).n) :
    ∃ g : Replay.Frame, g.pc = pc b i ∧ Ready b p i (regs w g) ∧
      regs w g = routeRegs b i ((mode b).after p i w.e.initial) ∧
      ∀ n, run w (n+19) f = run w n g := by
  have head : (mode b).prologue.length+1 = 25 := by cases b <;> rfl
  rw [← head] at code
  have h := startFrom live code
  rw [entryCode,List.append_assoc] at h
  have idx : (mode b).after p i w.e.initial 25 = some i := by cases b <;> rfl
  obtain ⟨g,rg,pg,rest,step⟩ := routing (w := w) hi idx f _ live.2 h
  have len : (routeCode b).length = 18 := rfl
  rw [live.1,head,len] at pg
  rw [len] at step
  have flag : regs w g 44 = some (decide (pkg b i < 2)).toNat := by rw [rg]; rfl
  have go (n : Nat) := branch (n := n) (w := w) (f := g) (access rest).1 flag
  have ready : Ready b p i (regs w g) := by
    rw [rg]
    cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  by_cases bottom : pkg b i < 2
  · refine ⟨{g with pc := splitPC b},by simp [pc,bottom],ready,rg,fun n => ?_⟩
    rw [show n+19 = n+1+18 by omega,step,go,ite_eq_left (decide_eq_true bottom)]
  · refine ⟨g.adv,by simp [pc,bottom,Replay.Frame.adv,pg],ready,rg,fun n => ?_⟩
    rw [show n+19 = n+1+18 by omega,step,go,ite_eq_right (by simp [bottom])]

end Companion
end ExpLUT.InitPTX
