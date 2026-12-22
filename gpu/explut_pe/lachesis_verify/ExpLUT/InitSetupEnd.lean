import ExpLUT.InitLocal
import ExpLUT.InitFront

/-! Conversion of the generic local pointer, private result reload,
in-place modular addition and global publication in peSetup. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Setup

def generic (b : Bool) := if b then 4069 else 4771
def cv (b : Bool) := if b then 7495 else 8062
def endPC (b : Bool) := if b then 8392 else 8587
def convert (d src : Nat) : Code := [
  (none,.alu (.sub 64) d [.reg src,.imm 17592186044416]),
  (none,.alu (.setp .lt 64 false) (d+1) [.reg d,.imm 16777216]),
  (none,.alu .selp (d+2) [.reg d,.imm 2147483648,.reg (d+1)]),
  (none,.alu (.add 64) (d+3) [.reg (d+2),.imm 0])]

def reload (b : Bool) : Code :=
  convert (cv b) (generic b) ++ Local.load (cv b+3) (cv b+4) (32*(mode b).L)

theorem stamp_below (r : RF) (d : Nat) (vs : List Nat) : Below r (stamp r d vs) d := by
  induction vs generalizing r d with
  | nil => exact fun _ _ => rfl
  | cons v vs ih =>
    intro t ht
    exact (ih (put r d v) (d+1) t (by omega)).trans (put_lt r v ht)

theorem convert_ok {d src : Nat} {w : World} {r : RF}
    (h : r src = some 17592186830848) :
    ∃ s, Block w r (convert d src) s ∧ Below r s d ∧ s (d+3) = some 786432 := by
  refine ⟨stamp r d [786432,1,786432,786432],?_,?_,?_⟩
  · unfold convert
    refine Block.cons (alu [17592186830848,17592186044416] 786432 ?_ rfl rfl rfl) ?_
    · simp [arg,h]
    refine Block.cons (alu [786432,16777216] 1 ?_ rfl rfl rfl) ?_
    · simp [arg,put_same]
    refine Block.cons (alu [786432,2147483648,1] 786432 ?_ rfl rfl rfl) ?_
    · simp [arg,put_same,put_lt _ _ (Nat.lt_succ_self d)]
    refine Block.cons (alu [786432,0] 786432 ?_ rfl rfl rfl) Block.nil
    simp [arg,put_same]
  · exact stamp_below r d _
  · exact put_same ..

theorem shape (b : Bool) :
    16 < cv b ∧ (mode b).mix.ptr < cv b ∧
    (mode b).mix.data = reversed (cv b+4+32*(mode b).L-1) ∧
    (mode b).mix.table = 16 ∧ (mode b).mix.reload = true ∧
    0+8*(32*(mode b).L) ≤ (mode b).bytes ∧
    endPC b + (reload b).length = (mode b).cut ∧ (reload b).length ≤ 228 := by
  simp only [reload,List.length_append,Local.length]
  cases b <;> exact ⟨by decide,by decide,rfl,rfl,rfl,by decide,by decide,by decide⟩

variable {b : Bool} {m : Bytes} {l : Lane} {x y q : Nat → Nat}
  {p : Dense.Layout} {st : Stage} {steps i : Nat}
  {r : RF} {f : Replay.Frame} {body : Code} {fuel : Nat}

def Live (b : Bool) (p : Dense.Layout) (i : Nat) (r : RF) :=
  r (generic b) = some 17592186830848 ∧
  r ((mode b).mix.ptr) = some ((mode b).pointer p i) ∧
  r 16 = some p.cfg

theorem reload_ok (eq : l.a = mode b) (argEq : l.p.cfg = p.cfg)
    (live : Live b p i r) (localBytes : l.resident m 0 (32*(mode b).L) x) :
    ∃ s, Block (l.w m) r (reload b) s ∧
      (mode b).mix.Live l ((mode b).pointer p i) x q s := by
  obtain ⟨lo,ptr,data,cfg,cached,room,_⟩ := shape b
  obtain ⟨u,cvOK,keep,ready⟩ := convert_ok (d := cv b) (w := l.w m) live.1
  obtain ⟨s,loads,below,arr⟩ := Local.reverse (d := cv b+4) (base := 0)
    ready (by decide) (by rw [eq]; exact room) localBytes (by omega) (Nat.le_refl _)
  refine ⟨s,cvOK.append loads,?_,?_,?_,?_⟩
  · exact (below _ (by omega)).trans ((keep _ ptr).trans live.2.1)
  · intro j hj
    rw [data]
    apply arr
    rw [Mode.count (mode b) (by intro h; cases h)] at hj
    exact hj
  · intro _
    rw [cfg,argEq]
    exact (below _ (by omega)).trans ((keep _ lo).trans live.2.2)
  · simp [cached]

theorem finish (tmpl : Template (mode b) body)
    (code : Segment body (endPC b) (reload b))
    (fr : Fresh m) (data : Residues (mode b) p steps st m i x y q)
    (localBytes : ((mode b).lane p steps st body i).resident m 0 (32*(mode b).L) x)
    (pc : f.pc = endPC b)
    (live : Live b p i (regs (((mode b).lane p steps st body i).w m) f))
    (budget : 1797 ≤ fuel) :
    ∃ u g, run (((mode b).lane p steps st body i).w m) fuel f = some ⟨g,u⟩ ∧
      g.pc = body.length ∧ Fresh u ∧
      stored p.heap u = (mode b).output p i x y q (stored p.heap m) ∧
      snapshot p.heap u = (mode b).output p i x y q (snapshot p.heap m) := by
  let l := (mode b).lane p steps st body i
  have locs := code.split
  rw [← pc] at locs
  obtain ⟨s,blk,ready⟩ := reload_ok (l := l) (q := q) rfl rfl live localBytes
  obtain ⟨g,rg,pg,_,entry⟩ := blk f _ rfl locs
  obtain ⟨_,_,_,_,_,_,next,le⟩ := shape b
  rw [pc,next] at pg
  rw [← rg] at ready
  obtain ⟨u,z,replay,hz,fr',sto,snap⟩ := setup_companion_finish (.inl rfl)
    tmpl fr data pg ready (by omega : 1569 ≤ fuel-(reload b).length)
  specialize entry (fuel-(reload b).length)
  rw [Nat.sub_add_cancel (by omega)] at entry
  exact ⟨u,z,entry.trans replay,hz,fr',sto,snap⟩

end Setup
end ExpLUT.InitPTX
