import ExpLUT.ReplayBytes
import ExpLUT.PEGrid

/-! Straight-line replay in the sparse checker. The register specification uses
a function instead of a hash table. Every use of this rule consumes actual
instructions from the code and accounts for both fetch and fuel. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

structure World where
  e : E
  init : Loc → Val
  allow : Ev Loc → Bool
  m : Bytes

abbrev RF := Reg → Option Nat
def put (r : RF) (d x : Nat) : RF := fun i => if i = d then some x else r i
def regs (w : World) (f : Replay.Frame) := (f.view w.e).regs
def run (w : World) (fuel : Nat) (f : Replay.Frame) :=
  Checked.drive w.allow w.e w.init w.e.code.toArray fuel f w.m

theorem setRF (w : World) (f : Replay.Frame) (d x : Nat) :
    regs w (f.set d x) = put (regs w f) d x := by
  funext j
  by_cases h : j = d <;>
    simp [regs,Replay.Frame.set,Replay.Frame.view,Std.HashMap.getElem?_insert,put,h,Ne.symm]

def Cycle (w : World) (r : RF) (ins : Guard Reg × Instr Reg) (s : RF) :=
  ∀ f, regs w f = r → w.e.code[f.pc]? = some ins →
    ∃ g, regs w g = s ∧ g.pc = f.pc + 1 ∧ ∀ n, run w (n+1) f = run w n g

def Block (w : World) (r : RF) (cs : Code) (s : RF) :=
  ∀ f suffix, regs w f = r → w.e.code.drop f.pc = cs ++ suffix →
    ∃ g, regs w g = s ∧ g.pc = f.pc + cs.length ∧
      w.e.code.drop g.pc = suffix ∧ ∀ n, run w (n+cs.length) f = run w n g

variable {w : World} {r s t : RF} {cs ds : Code} {ins : Guard Reg × Instr Reg}

theorem Block.nil : Block w r [] r := by
  intro f suffix reg code
  exact ⟨f,reg,rfl,code,fun _ => rfl⟩

theorem access {l : Code} {pc : Nat} (h : l.drop pc = ins :: cs) :
    l[pc]? = some ins ∧ l.drop (pc+1) = cs := by
  constructor
  · simpa using congrArg List.head? h
  · rw [← List.drop_drop,h]; rfl

theorem Block.cons (a : Cycle w r ins s) (b : Block w s cs t) :
    Block w r (ins :: cs) t := by
  intro f suffix reg code
  rw [List.cons_append] at code
  obtain ⟨fetch,next⟩ := access code
  obtain ⟨g,rg,pc,h⟩ := a f reg fetch
  obtain ⟨u,ru,p,body,e⟩ := b g suffix rg (pc.symm ▸ next)
  refine ⟨u,ru,by rw [p,pc,List.length_cons];omega,body,fun n => ?_⟩
  rw [List.length_cons,← Nat.add_assoc,h,e]

theorem Block.append (a : Block w r cs s) (b : Block w s ds t) :
    Block w r (cs ++ ds) t := by
  intro f suffix reg code
  rw [List.append_assoc] at code
  obtain ⟨g,rg,pc,tail,h⟩ := a f _ reg code
  obtain ⟨u,ru,p,body,e⟩ := b g _ rg tail
  refine ⟨u,ru,by rw [p,pc,List.length_append];omega,body,fun n => ?_⟩
  rw [List.length_append,Nat.add_comm cs.length,← Nat.add_assoc,h,e]

def arg (r : RF) : Src Reg → Option Nat
  | .imm x => some x
  | .reg i => r i
  | _ => none

theorem operands {f : Replay.Frame} (h : regs w f = r) (xs : List (Src Reg)) (vs : List Nat)
    (eq : xs.mapM (arg r) = some vs) :
    xs.mapM (TState.val w.e (f.view w.e)) = some vs := by
  induction xs generalizing vs with
  | nil => exact eq
  | cons a xs ih =>
    cases ha : arg r a with
    | none => simp [ha] at eq
    | some x =>
      have hx : (f.view w.e).val w.e a = some x := by
        rw [← h] at ha
        cases a <;> first | exact ha | contradiction
      cases hy : xs.mapM (arg r) with
      | none => simp [ha,hy] at eq
      | some ys => simpa [ha,hy,hx,ih ys hy] using eq

theorem alu {d : Nat} {op : AluOp} {src : List (Src Reg)}
    (vs : List Nat) (x : Nat) (args : src.mapM (arg r) = some vs)
    (arity : src.length = op.arity) (specified : op.unspec vs = none) (val : op.apply vs = x) :
    Cycle w r (none,.alu op d src) (put r d x) := by
  intro f rf fetch
  refine ⟨(f.set d x).adv,?_,rfl,?_⟩
  · change regs w (f.set d x) = _
    rw [setRF,rf]
  intro n
  unfold run
  rw [Checked.drive,List.getElem?_toArray,fetch]
  have srcs := operands rf _ _ args
  have ok : ∃ q, Replay.issue w.e w.init w.m f none (.alu op d src) = some q ∧
      q.out = quiet ∧ q.next = (f.set d x).adv := by
    rw [Replay.issue]
    split
    · grind
    next cs eq =>
      have h : cs = vs := by grind
      subst cs
      simp [arity,specified,val]
  obtain ⟨q,issue,out,frame⟩ := ok
  simp [issue,out,frame,quiet,publish,done]

def Param (w : World) (k v : Nat) (ls : List Loc) :=
  v < 2^(8*k) ∧ readLE w.init w.m ls = some v ∧
    w.allow (.acc ⟨ls,.read .weak .ret (.num v)⟩) = true

theorem scalar {d a k : Nat} {l0 : List Loc} {x0 : Nat}
    (loc : w.e.elems (.sp .param) k 1 a = some [l0])
    (p0 : Param w k x0 l0) :
    Cycle w r (none,.ld .weak (.sp .param) k [d] (.imm a)) (put r (d) x0) := by
  intro f rf fetch
  refine ⟨(f.set (d) x0).adv,?_,rfl,?_⟩
  · change regs w (f.set (d) x0) = _
    simp only [setRF,rf]
  intro n
  unfold run
  rw [Checked.drive,List.getElem?_toArray,fetch]
  let ev (ls : List Loc) (y : Nat) : Ev Loc := .acc ⟨ls,.read .weak .ret (.num y)⟩
  have ok : ∃ q, Replay.issue w.e w.init w.m f none
      (.ld .weak (.sp .param) k [d] (.imm a)) = some q ∧
      q.out = ⟨[[ev l0 x0]],[]⟩ ∧ q.next = (f.set (d) x0).adv := by
    rw [Replay.issue]
    simp only [TState.val,List.length_cons,List.length_nil]
    split
    · grind
    next ls eq =>
      have h : ls = [l0] := Option.some.inj (eq.symm.trans loc)
      subst ls
      simp [p0.2.1,Nat.mod_eq_of_lt p0.1,Loaded,ev,Replay.Frame.load]
  obtain ⟨q,issue,out,frame⟩ := ok
  simp [issue,out,frame,ev,p0.2.2,p0.2.1,publish,event,done]

theorem pair {d a k : Nat} {l0 l1 : List Loc} {x0 x1 : Nat}
    (loc : w.e.elems (.sp .param) k 2 a = some [l0,l1])
    (p0 : Param w k x0 l0) (p1 : Param w k x1 l1) :
    Cycle w r (none,.ld .weak (.sp .param) k [d,d+1] (.imm a)) (put (put r (d) x0) (d+1) x1) := by
  intro f rf fetch
  refine ⟨((f.set (d) x0).set (d+1) x1).adv,?_,rfl,?_⟩
  · change regs w ((f.set (d) x0).set (d+1) x1) = _
    simp only [setRF,rf]
  intro n
  unfold run
  rw [Checked.drive,List.getElem?_toArray,fetch]
  let ev (ls : List Loc) (y : Nat) : Ev Loc := .acc ⟨ls,.read .weak .ret (.num y)⟩
  have ok : ∃ q, Replay.issue w.e w.init w.m f none
      (.ld .weak (.sp .param) k [d,d+1] (.imm a)) = some q ∧
      q.out = ⟨[[ev l0 x0,ev l1 x1]],[]⟩ ∧ q.next = ((f.set (d) x0).set (d+1) x1).adv := by
    rw [Replay.issue]
    simp only [TState.val,List.length_cons,List.length_nil]
    split
    · grind
    next ls eq =>
      have h : ls = [l0,l1] := Option.some.inj (eq.symm.trans loc)
      subst ls
      simp [p0.2.1,Nat.mod_eq_of_lt p0.1,p1.2.1,Nat.mod_eq_of_lt p1.1,Loaded,ev,Replay.Frame.load]
  obtain ⟨q,issue,out,frame⟩ := ok
  simp [issue,out,frame,ev,p0.2.2,p0.2.1,p1.2.2,p1.2.1,publish,event,done]

theorem quad {d a k : Nat} {l0 l1 l2 l3 : List Loc} {x0 x1 x2 x3 : Nat}
    (loc : w.e.elems (.sp .param) k 4 a = some [l0,l1,l2,l3])
    (p0 : Param w k x0 l0) (p1 : Param w k x1 l1) (p2 : Param w k x2 l2) (p3 : Param w k x3 l3) :
    Cycle w r (none,.ld .weak (.sp .param) k [d,d+1,d+2,d+3] (.imm a)) (put (put (put (put r (d) x0) (d+1) x1) (d+2) x2) (d+3) x3) := by
  intro f rf fetch
  refine ⟨((((f.set (d) x0).set (d+1) x1).set (d+2) x2).set (d+3) x3).adv,?_,rfl,?_⟩
  · change regs w ((((f.set (d) x0).set (d+1) x1).set (d+2) x2).set (d+3) x3) = _
    simp only [setRF,rf]
  intro n
  unfold run
  rw [Checked.drive,List.getElem?_toArray,fetch]
  let ev (ls : List Loc) (y : Nat) : Ev Loc := .acc ⟨ls,.read .weak .ret (.num y)⟩
  have ok : ∃ q, Replay.issue w.e w.init w.m f none
      (.ld .weak (.sp .param) k [d,d+1,d+2,d+3] (.imm a)) = some q ∧
      q.out = ⟨[[ev l0 x0,ev l1 x1,ev l2 x2,ev l3 x3]],[]⟩ ∧ q.next = ((((f.set (d) x0).set (d+1) x1).set (d+2) x2).set (d+3) x3).adv := by
    rw [Replay.issue]
    simp only [TState.val,List.length_cons,List.length_nil]
    split
    · grind
    next ls eq =>
      have h : ls = [l0,l1,l2,l3] := Option.some.inj (eq.symm.trans loc)
      subst ls
      simp [p0.2.1,Nat.mod_eq_of_lt p0.1,p1.2.1,Nat.mod_eq_of_lt p1.1,p2.2.1,Nat.mod_eq_of_lt p2.1,p3.2.1,Nat.mod_eq_of_lt p3.1,Loaded,ev,Replay.Frame.load]
  obtain ⟨q,issue,out,frame⟩ := ok
  simp [issue,out,frame,ev,p0.2.2,p0.2.1,p1.2.2,p1.2.1,p2.2.2,p2.2.1,p3.2.2,p3.2.1,publish,event,done]

theorem branch {f : Replay.Frame} {d pc n : Nat} {b : Bool}
    (fetch : w.e.code[f.pc]? = some (some (d,true),.bra pc))
    (flag : regs w f d = some b.toNat) :
    run w (n+1) f = run w n (if b then {f with pc} else f.adv) := by
  have guard : Guard.eval w.e (f.view w.e) (some (d,true)) = some b := by
    unfold regs at flag
    cases b <;> simp [Guard.eval,TState.val,flag]
  unfold run
  rw [Checked.drive,List.getElem?_toArray,fetch]
  have ok : ∃ q, Replay.issue w.e w.init w.m f (some (d,true)) (.bra pc) = some q ∧
      q.out = quiet ∧ q.next = (if b then {f with pc} else f.adv) := by
    rw [Replay.issue]
    split
    · grind
    next v eq =>
      have h : v = b := by grind
      subst v
      simp
  obtain ⟨q,issue,out,frame⟩ := ok
  simp [issue,out,frame,quiet,publish,done]

theorem leave {f : Replay.Frame} {n : Nat}
    (fetch : w.e.code[f.pc]? = some (none,.exit)) (ok : w.allow .exit = true) :
    run w (n+1) f = some ⟨{f with pc := w.e.code.length},w.m⟩ := by
  unfold run
  rw [Checked.drive,List.getElem?_toArray,fetch]
  simp [Replay.issue,publish,event,done,ok]

end ExpLUT.InitPTX
