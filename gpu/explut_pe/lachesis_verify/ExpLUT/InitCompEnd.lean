import ExpLUT.InitDelta

/-! Compact output from the private MAC and delta words through the
cached-modulus subtraction and the checked final add/store sequence. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Companion

def delta (b : Bool) := if b then 7375 else 6738
def scaleReg (b : Bool) := if b then 10018 else 9285
def localReg (b : Bool) := if b then 12495 else 11762
def table (b : Bool) := if b then 12722 else 11893
def outReg (b : Bool) := if b then 13856 else 12541
def startPC (b : Bool) := if b then 14480 else 12975

def prelude (b : Bool) : Code := [
  (none,.alu (.add 64) (localReg b) [.reg 3,.imm 0]),
  (none,.ld .weak (.sp .param) 8 [localReg b+1] (.imm 262160)),
  (none,.alu .mov (localReg b+2) [.reg (localReg b+1)])]

def endCode (b : Bool) :=
  prelude b ++ Local.load (localReg b) (localReg b+3) (count b) ++
    Delta.code (table b) (delta b) 0 (count b) ++
    [(none,.alu (.add 64) (outReg b) [.reg (localReg b+2),.reg (scaleReg b)])]

theorem profile (b : Bool) :
    19 < localReg b ∧ delta b + count b ≤ localReg b ∧ scaleReg b < localReg b ∧
    localReg b+3+count b = table b ∧ localReg b+2 < table b ∧
    table b+5*count b+(count b+15)/16 = outReg b ∧
    0+8*count b ≤ (mode b).bytes ∧ count b%16 = 0 ∧
    count b = 32*(mode b).L ∧ (mode b).mix.ptr = outReg b ∧
    (mode b).mix.table = table b ∧ (mode b).mix.reload = false ∧
    (mode b).mix.data = Delta.ans (table b) := by
  cases b <;>
    exact ⟨by decide,by decide,by decide,rfl,by decide,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem endLength (b : Bool) : startPC b + (endCode b).length = (mode b).cut ∧
    (endCode b).length ≤ 1362 := by
  have len := Delta.length (table b) (delta b) 0 (count b)
  simp only [endCode,List.length_append,Local.length,prelude,List.length_cons,List.length_nil]
  cases b <;> simp [Delta.first,table,count,mode,Mode.cut,startPC] at len ⊢ <;> omega

structure Initial (b : Bool) (p : Args) (i : Nat) (y : Nat → Nat) (r : RF) : Prop where
  localBase : r 3 = some 786432
  cfg : r 19 = some p.cfg
  offset : r (scaleReg b) = some (i*(mode b).stride)
  payload : ∀ j < count b, r (delta b+j) = some (y j)

variable {b : Bool} {p : Args} {m : Bytes} {l : Lane} {r : RF}
  {x y q : Nat → Nat} {f : Replay.Frame}

theorem prepare {w : World} (abi : ABI (mode b) p w) (h : r 3 = some 786432) :
    ∃ s, Block w r (prelude b) s ∧ Below r s (localReg b) ∧
      s (localReg b) = some 786432 ∧ s (localReg b+2) = some p.third := by
  refine ⟨stamp r (localReg b) [786432,p.third,p.third],?_,Setup.stamp_below _ _ _,?_,put_same ..⟩
  · unfold prelude
    refine Block.cons (alu [786432,0] 786432 ?_ rfl rfl rfl) ?_
    · simp [arg,h]
    refine Block.cons (abi.third.cycle _ _) ?_
    refine Block.cons (alu [p.third] p.third ?_ rfl rfl rfl) Block.nil
    simp [arg,put_same]
  · exact (put_lt _ _ (by omega : localReg b < localReg b+2)).trans
      ((put_lt _ _ (Nat.lt_succ_self _)).trans (put_same ..))

theorem arithmetic (eq : l.a = mode b) (fits : l.p.fits) (fr : Fresh m)
    (live : Initial b l.p l.i y r) (localBytes : l.resident m 0 (count b) x)
    (input : Delta.Inputs l m (table b) (delta b) (count b) x y q)
    (fit : l.p.third+l.i*(mode b).stride < B) :
    ∃ s, Block (l.w m) r (endCode b) s ∧
      (mode b).mix.Live l (l.p.third+l.i*(mode b).stride) (Delta.value x y q) q s := by
  have args : ABI (mode b) l.p (l.w m) := by
    rw [← eq]
    exact abi fits fr
  obtain ⟨cfg,low,off,limit,ptr,last,room,_,size,atPtr,atQ,cached,atX⟩ := profile b
  obtain ⟨u,start,keep,base,ct⟩ := prepare args live.localBase
  obtain ⟨v,read,hold,arr⟩ := Local.reverse (d := localReg b+3) (base := 0) base
    (by decide) (by rw [eq]; exact room) localBytes (by omega) (Nat.le_refl _)
  rw [limit] at arr
  have ready : Delta.Start l (table b) (delta b) (count b) x y v := by
    refine ⟨(hold _ (by omega)).trans ((keep _ cfg).trans live.cfg),arr,?_⟩
    intro j hj
    exact (hold _ (by omega)).trans ((keep _ (by omega)).trans (live.payload j hj))
  obtain ⟨z,sub,retained,saved⟩ := Delta.run_all input ready
  have third := (retained _ ptr).trans ((hold _ (by omega)).trans ct)
  have scale := (retained _ (by omega : scaleReg b < table b)).trans
    ((hold _ (by omega)).trans ((keep _ off).trans live.offset))
  have addr := add64 (w := l.w m) (d := outReg b) third scale fit
  refine ⟨_,((start.append read).append sub).append (Block.cons addr Block.nil),?_,?_,?_,?_⟩
  · rw [atPtr,put_same]
  · intro j hj
    rw [(mode b).count (by intro e; cases e),← size] at hj
    rw [atX,put_lt _ _ (by unfold Delta.ans; omega),saved.diff _ hj]
  · simp [cached]
  · intro _ j hj
    rw [(mode b).count (by intro e; cases e),← size] at hj
    rw [Mix.modulus,cached,ite_eq_right (by decide),atQ]
    have lt : j/16 < (count b+15)/16 := by omega
    exact (put_lt _ _ (by omega : table b+81*(j/16) < outReg b)).trans (saved.qReg _ lt)

theorem finish {p : Dense.Layout} {body : Code} {i steps fuel : Nat} {st : Stage}
    {old : Nat → Nat}
    (tmpl : Template (mode b) body) (code : Segment body (startPC b) (endCode b))
    (fr : Fresh m) (fits : (Task.companion.args p).fits)
    (data : Residues (mode b) p steps st m i (Delta.value x y q) old q)
    (input : Delta.Inputs ((mode b).lane p steps st body i) m (table b) (delta b) (count b) x y q)
    (localBytes : ((mode b).lane p steps st body i).resident m 0 (count b) x)
    (pc : f.pc = startPC b)
    (live : Initial b (Task.companion.args p) i y (regs (((mode b).lane p steps st body i).w m) f))
    (budget : 2931 ≤ fuel) :
    ∃ u g, run (((mode b).lane p steps st body i).w m) fuel f = some ⟨g,u⟩ ∧
      g.pc = body.length ∧ Fresh u ∧
      stored p.heap u = (mode b).output p i (Delta.value x y q) old q (stored p.heap m) ∧
      snapshot p.heap u = (mode b).output p i (Delta.value x y q) old q (snapshot p.heap m) := by
  let l := (mode b).lane p steps st body i
  have lim := Mode.limit data.room data.act
  have fit : l.p.third+l.i*(mode b).stride < B := by
    have := (mode b).width.1
    unfold Mode.dest Mode.pointer at lim
    change (mode b).origin p+i*(mode b).stride < B
    omega
  obtain ⟨s,block,ready⟩ := arithmetic (l := l) rfl fits fr live localBytes input fit
  have locs := code.split
  rw [← pc] at locs
  obtain ⟨g,rg,pg,_,entry⟩ := block f _ rfl locs
  obtain ⟨next,le⟩ := endLength b
  rw [pc,next] at pg
  rw [← rg] at ready
  obtain ⟨u,z,replay,hz,fr',sto,snap⟩ := setup_companion_finish (.inr rfl)
    tmpl fr data pg ready (by omega : 1569 ≤ fuel-(endCode b).length)
  specialize entry (fuel-(endCode b).length)
  rw [Nat.sub_add_cancel (by omega)] at entry
  exact ⟨u,z,entry.trans replay,hz,fr',sto,snap⟩

end Companion
end ExpLUT.InitPTX
