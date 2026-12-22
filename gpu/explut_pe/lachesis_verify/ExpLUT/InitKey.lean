import ExpLUT.InitOutputs

/-! Two-instruction signed-wide address calculation. No wrap for the dense
index and stride. The key stores leave the rest of every sampler record intact. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

theorem wide {x y : Nat} (hx : x < 2^31) (hy : y < 2^31) (hxy : x*y < B) :
    AluOp.apply (.mulWide 32 true) [x,y] = x*y := by
  have toS {x : Nat} (h : x < 2^31) : toInt 32 x = (x : Int) := by
    simp [toInt]; split <;> omega
  simp only [AluOp.apply,product,ite_true,toS hx,toS hy,← Int.natCast_mul,ofInt]
  unfold B at hxy
  omega

theorem scale {w : World} {r : RF} {idx ptr d stride i base : Nat}
    (index : r idx = some i) (dest : r ptr = some base)
    (lo : ptr < d) (hi : i < 2^31) (hs : stride < 2^31) (fit : base+i*stride < B) :
    ∃ s, Block w r (scaleAddr idx ptr d stride) s ∧ Below r s d ∧ s (d+1) = some (base+i*stride) := by
  let u := put r d (i*stride)
  have addr : u ptr = some base := (put_lt _ _ lo).trans dest
  refine ⟨put u (d+1) (base+i*stride),?_,?_,put_same ..⟩
  · unfold scaleAddr
    refine Block.cons (alu [i,stride] (i*stride) ?_ rfl rfl (wide hi hs (by omega))) ?_
    · simp [arg,index]
    exact Block.cons (add64 addr (put_same ..) fit) Block.nil
  intro t ht
  exact (put_lt _ _ (by omega : t < d+1)).trans (put_lt _ _ ht)

namespace Key
def mode (b : Bool) : Mode := ⟨.key,b⟩
def idx (b : Bool) := if b then 18514 else 21
def ptr (b : Bool) := if b then 18510 else 17099
def scratch (b : Bool) := if b then 18741 else 17229

theorem mapping (b : Bool) :
    keyHead b = scaleAddr (idx b) (ptr b) (scratch b) (mode b).stride ∧
    (keyPort b).ptr = scratch b+1 ∧ ptr b < scratch b ∧
    (∀ j < (keyPort b).count, (keyPort b).src j < scratch b) ∧
    (keyPort b).count ≤ 112 := by
  cases b <;> simp [keyHead,idx,ptr,scratch,keyPort,mode,Mode.stride] <;> omega

variable {p : Dense.Layout} {st : Stage} {b : Bool} {body : Code} {steps i fuel : Nat}
  {m : Bytes} {f : Replay.Frame} {v : Nat → Nat}

theorem finish (tmpl : Template (mode b) body) (fr : Fresh m)
    (hi : i < 4) (room : Dense.Room p ((mode b).shape steps) st .keyGen 4)
    (al : p.sample % 8 = 0)
    (cov : CoveredBytes p.heap ((mode b).dest p i) (8*(keyPort b).count))
    (pc : f.pc = (mode b).cut) (budget : 115 ≤ fuel)
    (live : let l := (mode b).lane p steps st body i
            let r := regs (l.w m) f
            r (idx b) = some i ∧ r (ptr b) = some p.sample ∧
            ∀ j < (keyPort b).count, r ((keyPort b).src j) = some (v j) ∧ v j < B) :
    let l := (mode b).lane p steps st body i
    ∃ u g, run (l.w m) fuel f = some ⟨g,u⟩ ∧ g.pc = body.length ∧ Fresh u ∧
      stored p.heap u = paint ((mode b).dest p i) v 0 (keyPort b).count (stored p.heap m) ∧
      snapshot p.heap u = paint ((mode b).dest p i) v 0 (keyPort b).count (snapshot p.heap m) := by
  let l := (mode b).lane p steps st body i
  have slot : Slot l (p.sample+i*(mode b).stride+(keyPort b).off) (keyPort b).count :=
    Mode.slot (a := mode b) (body := body) (i := i) room hi al cov
  obtain ⟨khead,reg,lt,src,len⟩ := mapping b
  have fit : p.sample+i*(mode b).stride < B := by
    have := slot.fit
    have pos : 0 < (keyPort b).count := (mode b).width.1
    omega
  obtain ⟨s,blk,below,addr⟩ := scale (w := l.w m) live.1 live.2.1 lt
    (by omega) (mode b).width.2.2.1 fit
  have tail := tmpl.tail (show (mode b).task ≠ .enc by intro h; cases h)
  change body.drop (mode b).cut = (keyHead b ++ (keyPort b).stores 0 (keyPort b).count) ++ _ at tail
  rw [← pc,khead,List.append_assoc] at tail
  obtain ⟨g,rg,_,rest,exec⟩ := blk f _ rfl tail
  have ready : regs (l.w m) g (keyPort b).ptr = some (p.sample+i*(mode b).stride) := by
    rw [rg,reg,addr]
  have words : ∀ j < (keyPort b).count, regs (l.w m) g ((keyPort b).src j) = some (v j) ∧ v j < B := by
    intro j hj
    rw [rg,below _ (src j hj)]
    exact live.2.2 j hj
  obtain ⟨u,z,ok,stop,fresh,sto,snap⟩ := store_exit (l := l) (p := keyPort b)
    (m := m) (f := g) (base := p.sample+i*(mode b).stride) slot fr ready words rest
    (by omega : (keyPort b).count < fuel-2)
  specialize exec (fuel-2)
  rw [show (scaleAddr (idx b) (ptr b) (scratch b) (mode b).stride).length = 2 from rfl,
      Nat.sub_add_cancel (by omega)] at exec
  exact ⟨u,z,exec.trans ok,stop,fresh,sto,snap⟩

end Key
end ExpLUT.InitPTX
