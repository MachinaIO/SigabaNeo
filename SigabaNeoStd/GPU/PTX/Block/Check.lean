import SigabaNeoStd.GPU.PTX.Block.Scalar

/-! # Checking a consecutive sequence of scalar instructions

A trace supplies values for loads and byte images for stores. The conditions
require exact memory contents and permissions at every such instruction.
No ALU result, branch destination or register value is supplied by the trace.
-/

namespace PtxSym.Block.Scalar

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

inductive Access where
  | load (n : ℕ)
  | vector (vs : List ℕ)
  | store (N : Mem)
  | storeVec (N : Mem)

/-- Natural register contents of a vector load. A witness guarantees
that the registers fit the enclosing machine word. -/
def VectorAt (e : Env Reg Loc) (R : Loc → Prop) (M : Mem) (sp : Win)
    (w n : ℕ) (vs : List ℕ) : Prop :=
  ∃ us : List UInt64, us.map UInt64.toNat = vs ∧ ReadVector e R M sp w n us

def regs (vs : List ℕ) : List (Val × ℕ) := vs.map fun x => (.num x,x)

abbrev Post := Mem → Thread → Prop
abbrev Cont := List Access → Post

def need {α : Type} : Option α → (α → Prop) → Prop
  | some a, k => k a
  | none, _ => False

theorem need.out {α : Type} {x : Option α} {k : α → Prop} (h : need x k) :
    ∃ a, x = some a ∧ k a := by
  cases x with
  | none => exact False.elim h
  | some a => exact ⟨a,rfl,h⟩

def Exact (o : AluOp) (n : ℕ) (xs : List ℕ) := n = o.arity ∧ o.unspec xs = none

/-- The continuation receives the remaining memory facts, updated memory
and the values of all registers in scope. -/
def line (e : Env Reg Loc) (R W : Loc → Prop) (k : Cont) : PInstr → Cont
  | (none,.alu op d xs), a, m, v =>
    need (xs.mapM (v.val e)) fun ns =>
      Exact op xs.length ns ∧ k a m (v.set d (op.apply ns)).adv
  | (none,.unpack w ds x), a, m, v =>
    need (v.val e x) fun n => k a m (unpack v w ds n)
  | (none,.ld .weak sp w [d] x), .load val::a, m, v =>
    need (v.val e x) fun n => Load e R m sp w n val ∧ k a m (v.set d val).adv
  | (none,.ld .weak sp w ds x), .vector vs::a, m, v =>
    need (v.val e x) fun n => ds.length = vs.length ∧ VectorAt e R m sp w n vs ∧
      k a m (putRegs v ds (regs vs)).adv
  | (none,.st .weak sp w x [y]), .store m'::a, m, v =>
    need (v.val e x) fun n => need (v.val e y) fun val =>
      Written W m m' (Store e m' sp w n val) ∧ k a m' v.adv
  | (none,.st .weak sp w x ys), .storeVec m'::a, m, v =>
    need (v.val e x) fun n => need (ys.mapM (v.val e)) fun vs =>
      (∀ v ∈ vs, v < 2^64) ∧
      Written W m m' (WriteVector e m' sp w n (vs.map UInt64.ofNat)) ∧ k a m' v.adv
  | _, _, _, _ => False

def check (e : Env Reg Loc) (R W : Loc → Prop) (k : Post) : List PInstr → Cont
  | [] => fun a m v => match a with | [] => k m v | _ => False
  | op::ops => line e R W (check e R W k ops) op

variable {T : Type} {P : Machine T} {t : T} {s v : Thread} {R W : Loc → Prop}
  {M : Mem} {a : List Access} {op : PInstr} {ops : List PInstr}
  {k : Cont} {stop : Post}

set_option maxHeartbeats 1000000

private theorem unpack_pc (v : Thread) (w : ℕ) (ds : List Reg) (x : ℕ) : (unpack v w ds x).pc = v.pc + 1 := by
  unfold unpack TState.adv
  simp only
  generalize ds.zipIdx = ls
  induction ls generalizing v with
  | nil => rfl
  | cons head tail ih =>
    rw [List.foldl_cons]
    exact ih _

private theorem vector_pc (v : Thread) (ds : List Reg) (vs : List UInt64) : (putRegs v ds (choices vs)).adv.pc = v.pc+1 := by
  unfold putRegs TState.adv
  simp only
  generalize ds.zip (choices vs) = ls
  induction ls generalizing v with
  | nil => rfl
  | cons head tail ih =>
    rw [List.foldl_cons]
    exact ih _

theorem line_sound (h : Live s v) (atPc : (P.env t).code[s.pc]? = some op)
    (work : line (P.env t) R W k op a M v) :
    ∃ a' m s' v', Segment P t R W M s m s' ∧ Live s' v' ∧ v'.pc = v.pc+1 ∧ k a' m v' := by
  unfold line at work
  split at work <;> try contradiction
  · obtain ⟨ns,args,⟨arity,u⟩,k⟩ := work.out
    exact ⟨_,_,_,_,alu_step h.safe atPc arity (h.args args) u,(h.update _ _).adv,rfl,k⟩
  · obtain ⟨x,src,k⟩ := work.out
    exact ⟨_,_,_,_,unpack_step h.safe atPc (h.src src),h.unpack _ _ _,unpack_pc ..,k⟩
  · obtain ⟨n,addr,load,k⟩ := work.out
    exact ⟨_,_,_,_,.plain (.load h.safe atPc (h.src addr) load),(h.update _ _).adv,rfl,k⟩
  · obtain ⟨n,addr,len,⟨us,rfl,load⟩,k⟩ := work.out
    rw [List.length_map] at len
    rw [show regs (us.map UInt64.toNat) = choices us by simp [regs,choices,Function.comp_def]] at k
    exact ⟨_,_,_,_,.plain (.loadVector h.safe atPc (h.src addr) len load),h.vector _ _,vector_pc ..,k⟩
  · obtain ⟨n,addr,read⟩ := work.out
    obtain ⟨val,src,store,k⟩ := read.out
    exact ⟨_,_,_,_,store_step h.safe atPc (h.src addr) (h.src src) store,h.adv,rfl,k⟩
  · obtain ⟨n,addr,read⟩ := work.out
    obtain ⟨vs,args,bounded,store,k⟩ := read.out
    exact ⟨_,_,_,_,vector_step h.safe atPc (h.src addr) (h.args args) bounded store,h.adv,rfl,k⟩

/-- A finite computation ending with the indicated live register constraints.
The continuation may forget any register, including all intermediate ones. -/
def Reaches (P : Machine T) (t : T) (R W : Loc → Prop) (M : Mem) (s : Thread)
    (post : Post) : Prop := ∃ m s' v', Segment P t R W M s m s' ∧ Live s' v' ∧ post m v'

theorem check_sound (h : Live s v) (code : ops <+: (P.env t).code.drop v.pc)
    (work : check (P.env t) R W stop ops a M v) : Reaches P t R W M s stop := by
  induction ops generalizing a s v M with
  | nil =>
    cases a
    · exact ⟨_,_,_,.refl,h,work⟩
    · exact False.elim work
  | cons op tail ih =>
    obtain ⟨suffix,eq⟩ := code
    have atPc : (P.env t).code[s.pc]? = some op := by
      rw [h.pc,← Nat.add_zero v.pc,← List.getElem?_drop,← eq]
      rfl
    obtain ⟨a',m,s',v',one,live,pc,rest⟩ := line_sound h atPc work
    have code' : tail <+: (P.env t).code.drop v'.pc := by
      rw [pc,← List.tail_drop,← eq]
      exact ⟨suffix,rfl⟩
    obtain ⟨u,z,q,more,post⟩ := ih live code' rest
    exact ⟨u,z,q,one.trans more,post⟩

theorem Reaches.thenDo {post next : Post} (h : Reaches P t R W M s post)
    (k : ∀ m z q, Live z q → post m q → Reaches P t R W m z next) :
    Reaches P t R W M s next := by
  obtain ⟨m,z,q,first,live,post⟩ := h
  obtain ⟨u,w,b,more,finish⟩ := k m z q live post
  exact ⟨u,w,b,first.trans more,finish⟩

end PtxSym.Block.Scalar
