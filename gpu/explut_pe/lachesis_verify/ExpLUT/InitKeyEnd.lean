import ExpLUT.InitLocalStore
import ExpLUT.InitKey

/-! The actual final parameter fetch and private copy in peKeyGen. Both
halves of the polynomial are read and copied before projecting the low
half into the strided global target. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Key

def startPC (b : Bool) := if b then 20894 else 18520
def source (b : Bool) := if b then 18515 else 10042
def dest (b : Bool) := if b then 18516 else 17100
def start (b : Bool) := dest b + 1
def off (b : Bool) := if b then 5504 else 3200
def count (b : Bool) := if b then 224 else 128

def prepare (b : Bool) : Code :=
  if b then [
    (none,.ld .weak (.sp .param) 8 [18509] (.imm 262168)),
    (none,.alu .mov 18510 [.reg 18509]),
    (none,.alu .mov 18511 [.reg 2]),
    (none,.alu .mov 18512 [.reg 0]),
    (none,.alu .mov 18513 [.reg 1]),
    (none,.alu (.madLo 32) 18514 [.reg 18513,.reg 18512,.reg 18511]),
    (none,.alu (.add 64) 18515 [.reg 3,.imm 0]),
    (none,.alu (.add 64) 18516 [.reg 3,.imm 5504])]
  else [
    (none,.ld .weak (.sp .param) 8 [17098] (.imm 262168)),
    (none,.alu .mov 17099 [.reg 17098]),
    (none,.alu (.add 64) 17100 [.reg 3,.imm 3200])]

def copy (b : Bool) :=
  prepare b ++ Local.ascend (source b) (start b) 0 (count b) ++
    Local.save (dest b) (start b + ·) 0 (count b)

def Initial (b : Bool) (i : Nat) (r : RF) :=
  r 3 = some 786432 ∧ if b then
    r 0 = some 32 ∧ r 1 = some (i/32) ∧ r 2 = some (i%32)
  else r 21 = some i ∧ r 10042 = some 786432

def Ready (b : Bool) (i sample : Nat) (r : RF) :=
  r (idx b) = some i ∧ r (ptr b) = some sample ∧
  r (source b) = some 786432 ∧ r (dest b) = some (786432+off b)

variable {b : Bool} {i : Nat} {p : Args} {r : RF} {w : World}

theorem prep (args : ABI (mode b) p w) (init : Initial b i r) (act : i < 4) :
    ∃ s, Block w r (prepare b) s ∧ Ready b i p.fourth s := by
  obtain ⟨base,init⟩ := init
  cases b
  · obtain ⟨idx,src⟩ := (show r 21 = some i ∧ r 10042 = some 786432 from init)
    refine ⟨stamp r 17098 [p.fourth,p.fourth,789632],?_,idx,rfl,src,rfl⟩
    simp only [prepare,Bool.false_eq_true,ite_false]
    refine Block.cons (args.fourth.cycle _ _) ?_
    refine Block.cons (alu [p.fourth] p.fourth rfl rfl rfl rfl) ?_
    refine Block.cons (alu [786432,3200] 789632 ?_ rfl rfl rfl) Block.nil
    simp [arg,put,base]
  · obtain ⟨dim,cta,tid⟩ :=
      (show r 0 = some 32 ∧ r 1 = some (i/32) ∧ r 2 = some (i%32) from init)
    refine ⟨stamp r 18509 [p.fourth,p.fourth,i%32,32,i/32,i,786432,791936],?_,rfl,rfl,rfl,rfl⟩
    have mad : AluOp.apply (.madLo 32) [i/32,32,i%32] = i :=
      (Nat.mod_eq_of_lt (by omega : i/32*32+i%32 < 2^32)).trans (by omega)
    simp only [prepare,ite_true]
    refine Block.cons (args.fourth.cycle _ _) ?_
    refine Block.cons (alu [p.fourth] p.fourth rfl rfl rfl rfl) ?_
    refine Block.cons (alu [i%32] (i%32) (by simp [arg,put,tid]) rfl rfl rfl) ?_
    refine Block.cons (alu [32] 32 (by simp [arg,put,dim]) rfl rfl rfl) ?_
    refine Block.cons (alu [i/32] (i/32) (by simp [arg,put,cta]) rfl rfl rfl) ?_
    refine Block.cons (alu [i/32,32,i%32] i rfl rfl rfl mad) ?_
    refine Block.cons (alu [786432,0] 786432 (by simp [arg,put,base]) rfl rfl rfl) ?_
    refine Block.cons (alu [786432,5504] 791936 (by simp [arg,put,base]) rfl rfl rfl) Block.nil

theorem geometry (b : Bool) :
    idx b < start b ∧ ptr b < start b ∧ source b < start b ∧ dest b < start b ∧
    0+8*count b ≤ (mode b).bytes ∧ off b % 8 = 0 ∧ off b + 8*count b ≤ (mode b).bytes ∧
    (keyPort b).src = (start b+·) ∧ (keyPort b).count ≤ count b ∧
    startPC b + (prepare b).length + count b + count b = (mode b).cut ∧
    (prepare b).length + count b + count b ≤ 456 := by
  cases b <;> exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,rfl,by decide,by decide,by decide⟩

theorem publish {p : Dense.Layout} {body : Code} {m : Bytes} {f : Replay.Frame}
    {st : Stage} {steps fuel : Nat} {v : Nat → Nat}
    (tmpl : Template (mode b) body) (code : Segment body (startPC b) (copy b))
    (fit : (Task.key.args p).fits) (fr : Fresh m) (hi : i < 4)
    (room : Dense.Room p ((mode b).shape steps) st .keyGen 4)
    (al : p.sample % 8 = 0)
    (cov : CoveredBytes p.heap ((mode b).dest p i) (8*(keyPort b).count))
    (pc : f.pc = startPC b) (budget : 571 ≤ fuel)
    (live : Initial b i (regs (((mode b).lane p steps st body i).w m) f))
    (data : ((mode b).lane p steps st body i).resident m 0 (count b) v) :
    let l := (mode b).lane p steps st body i
    ∃ u g, run (l.w m) fuel f = some ⟨g,u⟩ ∧ g.pc = body.length ∧ Fresh u ∧
      stored p.heap u = paint ((mode b).dest p i) v 0 (keyPort b).count (stored p.heap m) ∧
      snapshot p.heap u = paint ((mode b).dest p i) v 0 (keyPort b).count (snapshot p.heap m) := by
  let l := (mode b).lane p steps st body i
  have args : ABI (mode b) (Task.key.args p) (l.w m) := abi fit fr
  obtain ⟨u,head,idx₀,ptr₀,src₀,dst₀⟩ := prep args live hi
  obtain ⟨il,pl,sl,dl,rd,align,wr,src,le,atPC,cost⟩ := geometry b
  have split := code.split
  rw [copy,List.append_assoc,List.append_assoc,← pc] at split
  obtain ⟨g,rg,pg,rest,exec⟩ := head f _ rfl split
  obtain ⟨s,reads,keep,words⟩ := Local.ascend_ok (l := l) (base := 0) src₀ (by decide) rd
    data sl (Nat.zero_add (count b))
  obtain ⟨z,rz,pz,tail,path⟩ := reads g _ rg rest
  have destEq : regs (l.w m) z (dest b) = some (786432+off b) := by
    rw [rz,keep _ dl,dst₀]
  obtain ⟨m',g',stable,_,rg',pg',_,save⟩ :=
    Local.save_ok (l := l) (m := m) (f := z) (base := off b) (src := (start b+·))
      (vs := v) destEq align wr fr
      (fun t ht => ⟨(congrFun rz _).trans (words t (Nat.zero_le t) ht),(data t ht).1⟩)
      (Nat.zero_add (count b)) (by intro t ht; omega) tail
  rw [Local.ascend_length] at path pz
  rw [pz,pg,pc,atPC] at pg'
  have keyLive : regs (l.w m') g' (idx b) = some i ∧ regs (l.w m') g' (ptr b) = some p.sample ∧
      ∀ j < (keyPort b).count, regs (l.w m') g' ((keyPort b).src j) = some (v j) ∧ v j < B := by
    rw [rg',rz]
    refine ⟨(keep _ il).trans idx₀,(keep _ pl).trans ptr₀,?_⟩
    intro j hj
    rw [src]
    exact ⟨words j (Nat.zero_le j) (by omega),(data j (by omega)).1⟩
  let n := fuel-((prepare b).length+count b+count b)
  obtain ⟨m₂,t,ok,end',fresh,sto,snap⟩ := finish (m := m') (f := g') (v := v) tmpl stable.fresh
    hi room al cov pg' (by unfold n; omega : 115 ≤ n) keyLive
  change Local.Same p.heap m m' at stable
  rw [stable.stored] at sto
  rw [stable.snapshot] at snap
  have eq : fuel = n+count b+count b+(prepare b).length := by unfold n; omega
  rw [eq]
  exact ⟨m₂,t,(exec _).trans ((path _).trans ((save _).trans ok)),end',fresh,sto,snap⟩

end Key
end ExpLUT.InitPTX
