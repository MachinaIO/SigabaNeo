import ExpLUT.InitStrip

/-! Dispatch of every setup lane and exact reads of the left anchor.
The input row is a low-half polynomial on a full-polynomial stride. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Setup

def mode (b : Bool) : Mode := ⟨.setup,b⟩
def flag (b : Bool) := (mode b).flag
def left (b : Bool) := (mode b).prologue.length+4
def right (b : Bool) := if b then 141 else 94
def joinPC (b : Bool) := if b then 4667 else 5136
def width (b : Bool) := 16*(mode b).L
def rowReg (b : Bool) := if b then 18 else 19
def first (b : Bool) := flag b+2
def qreg (b : Bool) := first b+width b
def test (b : Bool) : Code := [
  (none,.alu (.setp .lt 32 true) (flag b+1) [.reg (flag b-1),.imm (mode b).rows]),
  (some (flag b+1,true),.bra (left b)),
  (none,.bra (right b))]

def fetch (b : Bool) : Code :=
  scaleAddr (flag b-1) (rowReg b) (flag b+2) (mode b).stride ++
  strip (flag b+3) (first b+2) (width b) ++ [
    (none,.ld .weak (.sp .global) 8 [qreg b+2] (.disp 16 64 0)),
    (none,.bra (joinPC b))]

structure Static (b : Bool) (body : Code) : Prop where
  launch : Template (mode b) body
  test : Segment body ((mode b).prologue.length+1) (Setup.test b)
  fetch : Segment body (left b) (Setup.fetch b)

variable {b : Bool} {body : Code} {l : Lane} {m : Bytes} {i n : Nat} {p : Args}
  {r : RF} {f : Replay.Frame} {x : Nat → Nat} {q : Nat}

def ready (b : Bool) (p : Args) (i : Nat) (r : RF) :=
  r (flag b-1) = some i ∧ r 16 = some p.cfg ∧ r 17 = some p.pk ∧
  r (rowReg b) = some p.fourth ∧ r 3 = some 786432 ∧ r 7 = some 17592186830848

theorem init (r : RF) : ready b p i ((mode b).after p i r) := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem preserve {s : RF} (old : ready b p i r) (keep : Below r s (flag b+1)) :
    ready b p i s := by
  obtain ⟨i',cfg,pk,src,u,v⟩ := old
  have hi : rowReg b < flag b+1 ∧ 17 < flag b+1 ∧ 0 < flag b := by cases b <;> decide
  exact ⟨(keep _ (by omega)).trans i',(keep _ (by omega)).trans cfg,(keep _ (by omega)).trans pk,
    (keep _ hi.1).trans src,(keep _ (by omega)).trans u,(keep _ (by omega)).trans v⟩

def pc (b : Bool) (i : Nat) := if i < (mode b).rows then left b else right b
def spent (b : Bool) (i : Nat) := if i < (mode b).rows then 2 else 3

theorem fork {w : World} (code : Static b w.e.code)
    (entry : (mode b).Entry p i w f) (hi : i < (mode b).n) :
    ∃ g : Replay.Frame, g.pc = pc b i ∧ ready b p i (regs w g) ∧
    ∀ n, run w (n+spent b i) f = run w n g := by
  have st : ready b p i (regs w f) := by rw [entry.2]; exact init _
  have fit := (mode b).size.2
  have rows : (mode b).rows < 2^31 := by cases b <;> decide
  have h := startFrom entry code.test
  simp only [test,List.cons_append,List.nil_append] at h
  obtain ⟨fetch₁,next₁⟩ := access h
  obtain ⟨fetch₂,next₂⟩ := access next₁
  obtain ⟨fetch₃,_⟩ := access next₂
  let val := decide (i < (mode b).rows)
  have step : Cycle w (regs w f)
      (none,.alu (.setp .lt 32 true) (flag b+1) [.reg (flag b-1),.imm (mode b).rows])
      (put (regs w f) (flag b+1) val.toNat) :=
    alu [i,(mode b).rows] _ (by simp [arg,st.1]) rfl rfl (lt32 (by omega) rows)
  obtain ⟨g,rg,atPC,first⟩ := step f rfl fetch₁
  have keep := preserve (s := regs w g) st (fun t ht => (congrFun rg t).trans (put_lt _ _ ht))
  have vp : regs w g (flag b+1) = some val.toNat := by rw [rg,put_same]
  rw [← atPC] at fetch₂ fetch₃
  have br (n : Nat) := branch (n := n) fetch₂ vp
  by_cases act : i < (mode b).rows
  · refine ⟨{g with pc := left b},by simp [pc,act],keep,fun n => ?_⟩
    have v : val = true := decide_eq_true act
    rw [spent,ite_eq_left act,show n+2 = n+1+1 by omega,first,br,ite_eq_left v]
  · refine ⟨{g.adv with pc := right b},by simp [pc,act],keep,fun n => ?_⟩
    have v : val ≠ true := by simp [val,act]
    rw [spent,ite_eq_right act,show n+3 = n+1+1+1 by omega,first,br,ite_eq_right v]
    exact jump (f := g.adv) fetch₃

def Source (l : Lane) (b : Bool) (m : Bytes) (x : Nat → Nat) (q : Nat) :=
  Resident l m (l.p.fourth+l.i*(mode b).stride) (width b) x ∧
  Resident l m l.p.cfg 1 (fun _ => q)

def Loaded (b : Bool) (x : Nat → Nat) (q : Nat) (s : RF) :=
  s (qreg b+2) = some q ∧ ∀ j < width b, s (qreg b+1-j) = some (x j)

theorem leftRun (code : Static b l.body)
    (act : l.i < l.a.n) (atPC : f.pc = left b) (st : ready b l.p l.i (regs (l.w m) f))
    (input : Source l b m x q) :
    ∃ g : Replay.Frame, g.pc = joinPC b ∧ ready b l.p l.i (regs (l.w m) g) ∧
      Loaded b x q (regs (l.w m) g) ∧
      ∀ n, run (l.w m) (n+(width b+4)) f = run (l.w m) n g := by
  have h := code.fetch.split
  rw [fetch,List.append_assoc,List.append_assoc,← atPC] at h
  obtain ⟨row,table⟩ := input
  have low : rowReg b < flag b+2 ∧ 17 < flag b+2 ∧ 0 < width b := by cases b <;> decide
  have fit := row.fit
  have ismall := l.a.size.2
  obtain ⟨u,blk,preserve₁,dest⟩ := scale (w := l.w m) st.1 st.2.2.2.1 low.1
    (by omega) (mode b).width.2.2.1 (by omega : l.p.fourth+l.i*(mode b).stride < B)
  obtain ⟨g,rg,_,hs,exec⟩ := blk f _ rfl h
  obtain ⟨v,stripBlock,preserve₂,values⟩ := readStrip (d := first b+2) row act dest
    (by unfold first; omega) (Nat.le_refl _)
  obtain ⟨z,rz,_,rest,reads⟩ := stripBlock g _ rg hs
  have keep : Below (regs (l.w m) f) v (flag b+1) := by
    intro t ht
    exact (preserve₂ _ (by unfold first; omega)).trans (preserve₁ _ (by omega))
  have pre := preserve st keep
  have load := table.read (d := qreg b+2) act pre.2.1 (by decide : 0 < 1)
  simp only [List.cons_append,List.nil_append] at rest
  obtain ⟨fetch₁,next⟩ := access rest
  obtain ⟨fetch₂,_⟩ := access next
  obtain ⟨y,ry,py,readQ⟩ := load z rz fetch₁
  have kept : Below v (regs (l.w m) y) (flag b+1) := by
    intro t ht
    exact (congrFun ry t).trans (put_lt _ _ (by unfold qreg first; omega))
  refine ⟨{y with pc := joinPC b},rfl,preserve pre kept,?_,?_⟩
  · change Loaded b x q (regs (l.w m) y)
    rw [ry]
    refine ⟨put_same ..,fun j hj => ?_⟩
    rw [put_lt _ _ (by omega : qreg b+1-j < qreg b+2),
      show qreg b+1-j = first b+2+width b-1-j by unfold qreg; omega]
    exact values _ hj
  · intro n
    have bra := jump (w := l.w m) (f := y) (pc := joinPC b) (n := n) (by rw [py]; exact fetch₂)
    have len : (scaleAddr (flag b-1) (rowReg b) (flag b+2) (mode b).stride).length = 2 := rfl
    simp only [len] at exec
    rw [strip_len] at reads
    rw [show n+(width b+4) = (n+1+1+width b)+2 by omega,exec,reads,readQ,bra]

end Setup
end ExpLUT.InitPTX
