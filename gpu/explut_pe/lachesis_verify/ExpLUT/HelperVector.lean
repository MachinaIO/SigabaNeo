import ExpLUT.HelperInputs
import ExpLUT.HelperEntry

/-! The four-byte parameter vector is read before the lane guard, including for inactive lanes. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Helper
open Switch (Tower unroll Gives)


def locations4 (name : String) : List (List Loc) :=
  [[.byte name none 32],[.byte name none 33],[.byte name none 34],[.byte name none 35]]

def vector (d : Nat) : Instr Reg := .ld .weak (.sp .param) 1 [d,d+1,d+2,d+3] (.imm 262176)
def loaded (f : Replay.Frame) (d x : Nat) : Replay.Frame :=
  ((((f.set d x).set (d+1) 0).set (d+2) 0).set (d+3) 0).adv

private theorem compute {e : E} {init : Loc → Val} {accept : Ev Loc → Bool} {m : Bytes}
    {f : Replay.Frame} {d fuel x : Nat} {op : AluOp} {src : List (Src Reg)}
    (vs : List Nat) (fetch : e.code[f.pc]? = some (none,.alu op d src))
    (args : src.mapM (TState.val e (f.view e)) = some vs)
    (arity : src.length = op.arity) (specified : op.unspec vs = none) (val : op.apply vs = x) :
    Checked.drive accept e init e.code.toArray (fuel+1) f m =
    Checked.drive accept e init e.code.toArray fuel (f.set d x).adv m := by
  rw [Checked.drive,List.getElem?_toArray,fetch]
  have ok : ∃ q, Replay.issue e init m f none (.alu op d src) = some q ∧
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

private theorem loadVector {e : E} {init : Loc → Val} {accept : Ev Loc → Bool}
    {d fuel x : Nat} {f : Replay.Frame} {name : String} {m : Bytes}
    (fetch : e.code[f.pc]? = some (none,vector d))
    (loc : e.elems (.sp .param) 1 4 262176 = some (locations4 name))
    (first : readLE init m [.byte name none 32] = some x) (small : x = 0 ∨ x = 1)
    (b : readLE init m [.byte name none 33] = some 0)
    (c : readLE init m [.byte name none 34] = some 0)
    (d' : readLE init m [.byte name none 35] = some 0)
    (allow : ∀ j v, accept (.acc ⟨[.byte name none j],.read .weak .ret (.num v)⟩) = true) :
    Checked.drive accept e init e.code.toArray (fuel+1) f m =
    Checked.drive accept e init e.code.toArray fuel (loaded f d x) m := by
  rw [Checked.drive,List.getElem?_toArray,fetch]
  let ev (i y : Nat) : Ev Loc := .acc ⟨[.byte name none i],.read .weak .ret (.num y)⟩
  have ok : ∃ q, Replay.issue e init m f none (vector d) = some q ∧
      q.out = ⟨[[ev 32 x,ev 33 0,ev 34 0,ev 35 0]],[]⟩ ∧ q.next = loaded f d x := by
    rw [vector,Replay.issue]
    simp only [TState.val,List.length_cons,List.length_nil]
    split
    · grind
    next ls eq =>
      have h : ls = locations4 name := Option.some.inj (eq.symm.trans loc)
      subst ls
      rcases small with rfl|rfl <;>
        simp [locations4,first,b,c,d',Loaded,ev,loaded,Replay.Frame.load]
  obtain ⟨q,issue,out,frame⟩ := ok
  simp [issue,out,frame,ev,allow,publish,event,done,first,b,c,d']

private theorem abi {p : Lane} {h : Heap} {m : Bytes}
    (shape : p.L = 4 ∨ p.L = 7) (fit : p.Fits) (fresh : Fresh m) :
    let name := argName p.L ++ "_param_0"
    (p.env h).elems (.sp .param) 1 4 262176 = some (locations4 name) ∧
    readLE (p.init h) m [.byte name none 32] = some p.online.toNat ∧
    readLE (p.init h) m [.byte name none 33] = some 0 ∧
    readLE (p.init h) m [.byte name none 34] = some 0 ∧
    readLE (p.init h) m [.byte name none 35] = some 0 := by
  let name := argName p.L ++ "_param_0"
  have word (i : Nat) (n : Nat) (small : n < 256) (bit : bits p.packed (8*i) 8 = n) :
      readLE (p.init h) m [.byte name none i] = some n := by
    have eq : p.init h (.byte name none i) = .num n := by
      rw [Lane.init,Batch.init,Lane.batch]
      unfold name
      rcases shape with hl|hl <;> rw [hl] <;> exact congrArg Val.num bit
    simp [readLE,getByte,fresh name i,eq,small]
  have place : (p.env h).elems (.sp .param) 1 4 262176 = some (locations4 name) := by
    change ((scalarLaunch ⟨0,1,by decide⟩ (fun _ => none) []).env (kernel p.L) 0 0).elems
      (.sp .param) 1 4 262176 = _
    unfold name
    rcases shape with hl|hl <;> rw [hl] <;> decide +kernel
  have size : p.online.toNat < 256 := by cases p.online <;> decide
  obtain ⟨a,b,c,d,_⟩ := fit
  unfold B at a b c d
  refine ⟨place,word _ _ size ?_,word _ _ (by decide) ?_,word _ _ (by decide) ?_,word _ _ (by decide) ?_⟩
  all_goals unfold bits Lane.packed B; omega

def staged (L : Nat) : Replay.Frame :=
  let f := (({pc := 0} : Replay.Frame).set 3 depot).adv
  if L = 4 then
    let f := (f.set 4 depot).adv
    let f := (f.set 5 1).adv
    let f := (f.set 6 depot).adv
    (f.set 7 (depot+17592186044416)).adv
  else f

def Lane.after (p : Lane) := loaded (staged p.L) (if p.L = 4 then 8 else 4) p.online.toNat

end Helper
open Helper

local macro "iterLead " a:ident vs:term:max x:term:max : tactic => `(tactic|
  refine (Helper.compute (x := $x) $vs $a (by simp [TState.val,Replay.Frame.view,Replay.Frame.adv,
    Replay.Frame.set,Std.HashMap.getElem?_insert]) rfl rfl rfl).trans ?_)

theorem helper_vector {p : Lane} {h : Heap} {m : Bytes} {fuel : Nat}
    (shape : p.L = 4 ∨ p.L = 7) (fit : p.Fits) (fresh : Fresh m) :
    let e := p.env h
    Checked.drive (p.accept h) e (p.init h) e.code.toArray (fuel+entry p.L) {pc := e.entry} m =
    Checked.drive (p.accept h) e (p.init h) e.code.toArray fuel p.after m := by
  obtain ⟨loc,a,b,c,d⟩ := Helper.abi (h := h) shape fit fresh
  have lead (e : E) (eq : e.code = program p.L) (start : e.entry = 0) :
      Checked.drive (p.accept h) e (p.init h) e.code.toArray (fuel+entry p.L) {pc := e.entry} m =
      Checked.drive (p.accept h) e (p.init h) e.code.toArray (fuel+1) (staged p.L) m := by
    rw [start]
    rcases shape with hl|hl <;> rw [hl] at eq ⊢
    · have bodyEq : e.code = lead4 ++ mainBody 4 := eq
      have a : e.code[0]? = some (none,.alu .mov 3 [.imm 786432]) := by rw [bodyEq]; rfl
      have b : e.code[1]? = some (none,.alu (.sub 64) 4 [.reg 3,.imm 0]) := by rw [bodyEq]; rfl
      have c : e.code[2]? = some (none,.alu (.setp .lt 64 false) 5 [.reg 4,.imm 16777216]) := by rw [bodyEq]; rfl
      have d : e.code[3]? = some (none,.alu .selp 6 [.reg 4,.imm 2147483648,.reg 5]) := by rw [bodyEq]; rfl
      have u : e.code[4]? = some (none,.alu (.add 64) 7 [.reg 6,.imm 17592186044416]) := by rw [bodyEq]; rfl
      change Checked.drive _ _ _ _ (fuel+6) _ _ = _
      iterLead a [786432] 786432
      iterLead b [786432,0] 786432
      iterLead c [786432,16777216] 1
      iterLead d [786432,2147483648,1] 786432
      iterLead u [786432,17592186044416] (786432+17592186044416)
      rfl
    · have a : e.code[0]? = some (none,.alu .mov 3 [.imm 786432]) := by rw [eq]; rfl
      change Checked.drive _ _ _ _ (fuel+2) _ _ = _
      iterLead a [786432] 786432
      rfl
  refine (lead (p.env h) rfl rfl).trans ?_
  apply Helper.loadVector _ loc a _ b c d
  · intro _ _; rfl
  · rcases shape with hl|hl <;> simp only [show (p.env h).code = program p.L by rfl,hl] <;> rfl
  · cases p.online <;> simp

#print axioms helper_vector
end ExpLUT
