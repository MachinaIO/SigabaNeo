import ExpLUT.Machine

/-! Replay a decoded lane against initialized bytes. The checker uses a sparse
register file for long loops. Each issued instruction carries a proof against
the original Lachesis thread state and step relation. -/
namespace ExpLUT
open Lachesis Lachesis.Front

namespace Replay

abbrev Bytes := Std.HashMap Loc (Fin 256)

def getByte (init : Loc → Val) (m : Bytes) (l : Loc) : Option Nat :=
  match m[l]? with
  | some b => some b.val
  | none => match init l with
    | .num b => if b < 256 then some b else none
    | _ => none

def readLE (init : Loc → Val) (m : Bytes) : List Loc → Option Nat
  | [] => some 0
  | l :: ls => do return (← getByte init m l) + 256 * (← readLE init m ls)

def writeLE : Bytes → List Loc → Nat → Bytes
  | m, [], _ => m
  | m, l :: ls, v => writeLE (m.insert l ⟨v % 256, Nat.mod_lt _ (by decide)⟩) ls (v / 256)

abbrev exchange := Strength.strong (Rd.relaxed, Wr.relaxed) Scope.gpu

/-- Replay the emitted records independently of the register file. A missing
byte, a stale read, an unsupported event or an incorrect old RMW value fails. -/
def event (init : Loc → Val) (m : Bytes) : Ev Loc → Option Bytes
  | .exit => some m
  | .acc ⟨ls, .read .weak .ret (.num n)⟩ => do
    guard (readLE init m ls = some n)
    return m
  | .acc ⟨ls, .write .weak n⟩ => some (writeLE m ls n)
  | .acc ⟨ls, .rmw sem (.atom (.exch 1) 4) (some .ret) (.num n)⟩ => do
    guard (sem = exchange ∧ ls.length = 4 ∧ readLE init m ls = some n)
    let some (.num v) := Upd.eval (.atom (.exch 1) 4) (.num n) | none
    return writeLE m ls v
  | _ => none

def publish (init : Loc → Val) (m : Bytes) (r : StepOut Loc) : Option Bytes :=
  match r.unit with
  | [] => r.own.flatten.foldlM (event init) m
  | _ => none

structure Frame where
  pc : Nat
  regs : Std.HashMap Reg Nat := {}

def Frame.view (f : Frame) (e : E) : S :=
  { pc := f.pc, regs := fun r => f.regs[r]? <|> e.initial r }

def Frame.set (f : Frame) (r v : Nat) := { f with regs := f.regs.insert r v }
def Frame.adv (f : Frame) := { f with pc := f.pc + 1 }
def Frame.load (f : Frame) (xs : List (Reg × Val × Nat)) :=
  xs.foldl (fun t x => t.set x.1 x.2.2) f

private theorem view_set (e : E) (f : Frame) (r n : Nat) :
    (f.set r n).view e = (f.view e).set r n := by
  simp only [Frame.view, Frame.set, TState.set, Std.HashMap.getElem?_insert]
  congr 1
  funext i
  by_cases h : r = i <;> simp [h, Ne.symm]

private theorem view_load (e : E) (f : Frame) (xs : List (Reg × Val × Nat)) :
    (f.load xs).view e = xs.foldl (fun t x => t.set x.1 x.2.2) (f.view e) := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih => exact (ih (f.set a.1 a.2.2)).trans (by rw [view_set]; rfl)

private theorem view_adv (e : E) (f : Frame) :
    f.adv.view e = (f.view e).adv := rfl

def Reads (i : Instr Reg) : Prop :=
  match i with
  | .ld .. | .atom .. => True
  | _ => False

def input (e : E) (s : S) : Prop :=
  match e.code[s.pc]? with
  | some (_,i) => Reads i
  | none => False

def Determinate (e : E) (s : S) (g : Guard Reg) (i : Instr Reg)
    (out : StepOut Loc) (t : S) : Prop :=
  ∀ (c : Choice i) r u, step e s g i c = some (r,u) →
    (Reads i → r = out) → r = out ∧ u = t

private theorem load_values {ls : List (List Loc)} {xs ys : List (Val × Nat)} {k : Nat}
    (lens : ls.length = ys.length) (len : xs.length = ys.length)
    (valid : ∀ x ∈ xs, Loaded k x.1 x.2)
    (numeric : ∀ y ∈ ys, y.1 = .num y.2 ∧ Loaded k y.1 y.2)
    (eq : ((ls.zip xs).map fun (l,v,_) => Ev.acc ⟨l,.read .weak .ret v⟩) =
      ((ls.zip ys).map fun (l,v,_) => Ev.acc ⟨l,.read .weak .ret v⟩)) : xs = ys := by
  apply List.ext_getElem len
  intro i hi hj
  have h := congrArg (fun es => es[i]?) eq
  simp [List.getElem?_eq_getElem (show i < (ls.zip xs).length by simp [lens,len,hj]),
    List.getElem?_eq_getElem (show i < (ls.zip ys).length by simp [lens,hj])] at h
  obtain ⟨hy,ly⟩ := numeric _ (List.getElem_mem hj)
  have lx := valid _ (List.getElem_mem hi)
  rw [h,hy] at lx
  rw [hy] at ly
  exact Prod.ext h (lx.trans ly.symm)

/-- Proof fields are erased during replay. -/
structure Issued (e : E) (f : Frame) (g : Guard Reg) (i : Instr Reg) where
  out : StepOut Loc
  next : Frame
  legal : ∃ c : Choice i, step e (f.view e) g i c = some (out,next.view e)
  unique : Determinate e (f.view e) g i out (next.view e)
  terminal : out = done → next.pc = e.code.length

set_option maxHeartbeats 1800000

def issue (e : E) (init : Loc → Val) (m : Bytes) (f : Frame) :
    (g : Guard Reg) → (i : Instr Reg) → Option (Issued e f g i)
  | none, .exit => some ⟨done, {f with pc := e.code.length}, ⟨(),rfl⟩, by
      intro c r t h _
      simpa [step,Guard.eval,Instr.step,Frame.view,done,eq_comm] using h, fun _ => rfl⟩
  | g, .bra pc =>
    match h : g.eval e (f.view e) with
    | none => none
    | some b => some ⟨quiet, if b then {f with pc} else f.adv, ⟨(), by
        cases b <;> simp [step, h, Instr.step, quiet, show (f.view e).fault = false from rfl] <;> rfl⟩, by
        intro c r t v _
        cases b <;> simp [step,h,Instr.step,show (f.view e).fault = false from rfl] at v <;>
          exact ⟨v.1.symm,v.2.symm⟩, by simp [quiet,done]⟩
  | none, .alu op d srcs =>
    match h : srcs.mapM (TState.val e (f.view e)) with
    | none => none
    | some vs =>
      if ok : srcs.length = op.arity ∧ op.unspec vs = none then
        some ⟨quiet, (f.set d (op.apply vs)).adv, ⟨op.apply vs, by
          simp [step, Guard.eval, Instr.step, h, ok.1, AluOp.gives, ok.2,
            show (f.view e).fault = false from rfl, view_adv, view_set, quiet]⟩, by
          intro c r t v _
          change Nat at c
          by_cases hc : c = op.apply vs
          · subst c
            simp [step,Guard.eval,Instr.step,h,ok.1,AluOp.gives,ok.2,
              show (f.view e).fault = false from rfl] at v
            rw [view_adv,view_set]
            exact ⟨v.1.symm,v.2.symm⟩
          · simp [step,Guard.eval,Instr.step,h,ok.1,AluOp.gives,ok.2,hc,
              show (f.view e).fault = false from rfl] at v,
          by simp [quiet,done]⟩
      else none
  | none, .ld .weak sp k ds a =>
    match ha : (f.view e).val e a with
    | none => none
    | some p =>
      match hl : e.elems sp k ds.length p with
      | none => none
      | some ls => do
        let cs ← ls.mapM fun l => do
          let x ← readLE init m l
          return (Val.num x, x)
        if num : ls.length = cs.length ∧ ∀ c ∈ cs, c.1 = .num c.2 then
          if ok : cs.length = ds.length ∧ ∀ c ∈ cs, Loaded k c.1 c.2 then
            return ⟨⟨[(ls.zip cs).map fun (l,v,_) => .acc ⟨l,.read .weak .ret v⟩],[]⟩,
              (f.load (ds.zip cs)).adv, ⟨cs, by
                simp [step, Guard.eval, Instr.step, loadStep, show (f.view e).fault = false from rfl,
                  view_adv,view_load,ha,hl,guard]
                rw [ite_eq_left ok]
                rfl⟩, by
                intro c r t v same
                change List (Val × Nat) at c
                have er := same trivial
                refine ⟨er,?_⟩
                rw [er] at v
                by_cases good : c.length = ds.length ∧ ∀ z ∈ c, Loaded k z.1 z.2
                · simp [step,Guard.eval,Instr.step,loadStep,ha,hl,guard,
                    show (f.view e).fault = false from rfl] at v
                  rw [ite_eq_left good] at v
                  simp at v
                  have hc := load_values num.1 (good.1.trans ok.1.symm) good.2
                    (fun z hz => ⟨num.2 z hz,ok.2 z hz⟩) v.1
                  rw [hc] at v
                  rw [view_adv,view_load]
                  exact v.2.symm
                · simp [step,Guard.eval,Instr.step,loadStep,ha,hl,guard,
                    show (f.view e).fault = false from rfl] at v
                  rw [ite_eq_right good] at v
                  contradiction, by
                  intro h
                  simp [done] at h⟩
          else none
        else none
  | none, .st .weak sp k a xs =>
    match ha : (f.view e).val e a with
    | none => none
    | some p =>
      match hl : e.elems sp k xs.length p, hv : xs.mapM (TState.val e (f.view e)) with
      | some ls, some vs => some ⟨⟨[(ls.zip vs).map fun (l,x) =>
          .acc ⟨l,.write .weak (x % 2^(8*k))⟩],[]⟩, f.adv, ⟨(), by
          simp [step, Guard.eval, Instr.step, ha, hl, hv, show (f.view e).fault = false from rfl,
            view_adv]⟩, by
          intro c r t v _
          simp [step,Guard.eval,Instr.step,ha,hl,hv,show (f.view e).fault = false from rfl] at v
          exact ⟨v.1.symm,v.2.symm⟩, by
            intro h
            simp [done] at h⟩
      | _, _ => none
  | none, .atom sem (.sp .global) 4 .exch d a [.imm 1] =>
    match ha : (f.view e).val e a with
    | none => none
    | some p =>
      match hl : e.bytes (.sp .global) 4 4 p with
      | none => none
      | some ls => do
        let n ← readLE init m ls
        return ⟨⟨[[.acc ⟨ls,.rmw sem (.atom (.exch 1) 4) (some .ret) (.num n)⟩]],[]⟩,
          (f.set d (n % 2^32)).adv, ⟨(.num n,n % 2^32), by
            simp [step, Guard.eval, Instr.step, ha, hl, show (f.view e).fault = false from rfl,
              view_adv,view_set, Loaded, AtomUpd.of,show (f.view e).val e (.imm 1) = some 1 from rfl]⟩, by
            intro ⟨v,x⟩ r t valid same
            have eq := same trivial
            refine ⟨eq,?_⟩
            rw [eq] at valid
            by_cases hx : Loaded 4 v x
            · simp [step,Guard.eval,Instr.step,ha,hl,hx,AtomUpd.of,
                show (f.view e).fault = false from rfl,
                show (f.view e).val e (.imm 1) = some 1 from rfl] at valid
              obtain ⟨rfl,rfl⟩ := valid
              rw [view_adv,view_set,show x = n % 2^32 from hx]
            · simp [step,Guard.eval,Instr.step,ha,hx,show (f.view e).fault = false from rfl,
                show (f.view e).val e (.imm 1) = some 1 from rfl] at valid, by simp [done]⟩
  | _, _ => none

structure Result where
  frame : Frame
  bytes : Bytes

/-- A bound on the number of instructions, including exit. Errors report
the PC of a rejected instruction or the first instruction past the budget. -/
def drive (e : E) (init : Loc → Val) (code : Array (Guard Reg × Instr Reg)) :
    Nat → Frame → Bytes → Except Nat Result
  | 0, f, _ => .error f.pc
  | fuel+1, f, m =>
    match code[f.pc]? with
    | none => .error f.pc
    | some (g,i) =>
      match issue e init m f g i with
      | none => .error f.pc
      | some q =>
        match publish init m q.out with
        | none => .error f.pc
        | some m' =>
          if q.out = done then .ok ⟨q.next,m'⟩ else drive e init code fuel q.next m'

/-- A finite thread run ending in a real exit, with its exact byte history. -/
def Complete (e : E) (init : Loc → Val) (s : S) (m : Bytes) (r : Result) :=
  ∃ rs : List (StepOut Loc),
    Run e s (rs ++ [done]) (r.frame.view e) ∧
    RunBy (fun a out b => a.fault = false ∧ Valid e a out b ∧ Forced e a out b (input e a)) s (rs ++ [done]) (r.frame.view e) ∧
    (rs ++ [done]).foldlM (publish init) m = some r.bytes ∧
    (r.frame.view e).pc = e.code.length ∧ (r.frame.view e).fault = false

private theorem drive_ok {e init fuel f m r}
    (h : drive e init e.code.toArray fuel f m = .ok r) :
    Complete e init (f.view e) m r := by
  induction fuel generalizing f m with
  | zero => simp [drive] at h
  | succ fuel ih =>
    rw [drive] at h
    split at h
    · contradiction
    next g i fetch =>
      split at h
      · contradiction
      next q _ =>
        have valid : Valid e (f.view e) q.out (q.next.view e) := by
          unfold Valid
          rw [List.getElem?_toArray] at fetch
          change e.code[f.pc]? = _ at fetch
          rw [show (f.view e).pc = f.pc from rfl,fetch]
          exact q.legal
        have det : Forced e (f.view e) q.out (q.next.view e) (input e (f.view e)) := by
          intro r u v same
          rw [List.getElem?_toArray] at fetch
          unfold Valid at v
          unfold input at same
          rw [show (f.view e).pc = f.pc from rfl,fetch] at v same
          obtain ⟨c,hc⟩ := v
          exact q.unique c r u hc same
        split at h
        · contradiction
        next m' write =>
          split at h
          next stop =>
            cases h
            rw [stop] at valid det write
            exact ⟨[],⟨_,valid,rfl⟩,⟨_,⟨rfl,valid,det⟩,rfl⟩,by simp [write],q.terminal stop,rfl⟩
          next =>
            obtain ⟨rs,run,force,mem,pc,ok⟩ := ih h
            refine ⟨q.out :: rs,⟨_,valid,run⟩,⟨_,⟨rfl,valid,det⟩,force⟩,?_,pc,ok⟩
            simp only [List.cons_append, List.foldlM_cons, write]
            exact mem

def lane (e : E) (init : Loc → Val) (fuel : Nat) (m : Bytes := {}) :=
  drive e init e.code.toArray fuel { pc := e.entry } m

end Replay

theorem replay_lane {e init fuel m r}
    (h : Replay.lane e init fuel m = .ok r) :
    Replay.Complete e init e.start m r := by
  have result := Replay.drive_ok h
  simpa [Replay.Frame.view, Env.start] using result

#print axioms replay_lane
end ExpLUT
