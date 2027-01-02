import SigabaNeoStd.GPU.PTX.Block.Transfer
import SigabaNeoStd.GPU.PTX.Block.VectorRead

/-! # Single-lane execution from the instruction and the byte image

Only genuinely unspecified register values take an external choice. Vector
loads and atomic operations obtain all of their choices from memory. Every
step is checked by the imported Lachesis instruction semantics. -/

namespace PtxSym.Block.Eval

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {m m' : Mem} {s z : Thread} {e : Env Reg Loc}
  {g : Guard Reg} {i : Instr Reg} {r : StepOut Loc} {k : ℕ}

def scalar (g : Guard Reg) (i : Instr Reg) : Bool :=
  match g, i with
  | _, .bra .. | none, .ld .weak .. | none, .st .weak .. | none, .atom ..
  | none, .alu .. | none, .unpack .. | none, .exit | none, .havoc .. => true
  | _,_ => false

def value (m : Mem) (k : ℕ) (ls : List Loc) : Option (Val × ℕ) :=
  (read m ls).map fun n => (.num n,n % 2^(8*k))

/-- `x` is consulted only for a havoc instruction or an open ALU result. -/
def pick (e : Env Reg Loc) (s : Thread) (m : Mem) (x : ℕ) :
    (i : Instr Reg) → Option (Lachesis.Choice i)
  | .bra _ | .st .. | .unpack .. | .exit => some ()
  | .alu op _ args => do
    let ns ← args.mapM (s.val e)
    return if (op.unspec ns).isSome then x else op.apply ns
  | .havoc .. => some x
  | .ld _ sp k ds a => do
    let ls ← e.elems sp k ds.length (← s.val e a)
    ls.mapM (value m k)
  | .atom _ sp k _ _ a _ => do
    value m k (← e.bytes sp k k (← s.val e a))
  | _ => none

private theorem value_vector {cs : List (Val × ℕ)} {ls : List (List Loc)}
    (len : ls.length = cs.length) (values : ∀ c ∈ cs, Loaded k c.1 c.2)
    (acc : Access m (gets ls cs) m') : ls.mapM (value m k) = some cs := by
  rw [List.mapM_eq_some_iff_forall₂]
  induction ls generalizing cs with
  | nil => obtain rfl : cs = [] := List.eq_nil_of_length_eq_zero len.symm; exact .nil
  | cons l ls ih =>
    cases cs with
    | nil => cases len
    | cons c cs =>
      obtain ⟨v,n⟩ := c
      cases acc with
      | load hv hread rest =>
        refine .cons ?_ (ih (Nat.succ.inj len) (fun c h => values c (List.mem_cons_of_mem _ h)) rest)
        have h := values _ List.mem_cons_self
        simp only [Loaded] at h
        simp [value,read_iff.mpr ⟨hv,hread⟩,h]

private theorem value_atomic {ls : List Loc} {v : Val} {n : ℕ}
    {sem : Strength (Rd × Wr)} {u : AtomUpd} (h : Loaded k v n)
    (tr : Transfer m ⟨[[.acc ⟨ls,.rmw sem (.atom u k) (some .ret) v⟩]],[]⟩ m') :
    value m k ls = some (v,n) := by
  cases tr with
  | memory x =>
    cases x with
    | add32 len _ size bytes =>
      have hr := read_iff.mpr ⟨by rw [len]; exact size,bytes⟩
      simp only [Loaded] at h
      simp [value,hr,h]
    | maxU _ len _ size _ bytes =>
      have hr := read_iff.mpr ⟨by rw [len]; exact size,bytes⟩
      simp only [Loaded] at h
      simp [value,hr,h]

private theorem pick_load {sp : Win} {ds : List Reg} {a : Src Reg} {cs : List (Val × ℕ)}
    (st : step e s none (.ld .weak sp k ds a) cs = some (r,z)) (tr : Transfer m r m') :
    pick e s m 0 (.ld .weak sp k ds a) = some cs := by
  unfold step Instr.step loadStep at st
  simp only [Guard.eval,Bind.bind,Option.bind_some,↓reduceIte,Option.bind_eq_some_iff,Option.guard_eq_some',
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at st
  obtain ⟨_,_,addr,ha,ls,he,_,⟨len,values⟩,rfl,rfl⟩ := st
  have hlen : ls.length = cs.length := by
    rw [len]
    unfold Env.elems at he
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp he
    exact (List.mapM_eq_some_iff_forall₂.mp h).length_eq.symm.trans List.length_range
  have hx := tr.list (by
    change gets ls cs ≠ _
    unfold gets
    cases ls.zip cs <;> simp)
  simp only [pick,Bind.bind,ha,he,Option.bind_some]
  exact value_vector hlen values hx

private theorem pick_atom {sp : Win} {o : AtomOp} {d : Reg} {a : Src Reg}
    {srcs : List (Src Reg)} {c : Val × ℕ} {sem : Strength (Rd × Wr)}
    (st : step e s none (.atom sem sp k o d a srcs) c = some (r,z)) (tr : Transfer m r m') :
    pick e s m 0 (.atom sem sp k o d a srcs) = some c := by
  obtain ⟨v,n⟩ := c
  unfold step Instr.step at st
  simp only [Guard.eval,Bind.bind,Option.bind_some,↓reduceIte,Option.bind_eq_some_iff,Option.guard_eq_some',
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at st
  obtain ⟨_,_,addr,ha,ls,he,_,_,_,_,_,h,rfl,rfl⟩ := st
  simp only [pick,Bind.bind,ha,he,Option.bind_some]
  exact value_atomic h tr

private theorem pick_alu {d : Reg} {op : AluOp} {args : List (Src Reg)} {n : ℕ}
    (st : step e s none (.alu op d args) n = some (r,z)) :
    pick e s m n (.alu op d args) = some n := by
  unfold step Instr.step at st
  simp only [Guard.eval,Bind.bind,Option.bind_some,↓reduceIte,Option.bind_eq_some_iff,Option.guard_eq_some'] at st
  obtain ⟨_,_,vs,ha,_,⟨_,hv⟩,_⟩ := st
  simp only [pick,Bind.bind,ha,Option.bind_some,Option.pure_def,Option.some.injEq]
  cases h : op.unspec vs with
  | some => rfl
  | none =>
    simp only [AluOp.gives,h,beq_iff_eq] at hv
    exact hv.symm

set_option maxHeartbeats 1200000

theorem pick_complete (supported : scalar g i = true) {c : Lachesis.Choice i}
    (st : step e s g i c = some (r,z)) (tr : Transfer m r m') :
    ∃ x, pick e s m x i = some c := by
  unfold scalar at supported
  split at supported <;> try contradiction
  · exact ⟨0,rfl⟩
  · exact ⟨0,pick_load st tr⟩
  · exact ⟨0,rfl⟩
  · exact ⟨0,pick_atom st tr⟩
  · exact ⟨_,pick_alu st⟩
  · exact ⟨0,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨c,rfl⟩

def issue (e : Env Reg Loc) (s : Thread) (m : Mem) (x : ℕ) :
    Option (StepOut Loc × Thread × Mem) := do
  let (g,i) ← e.code[s.pc]?
  guard (scalar g i)
  let c ← pick e s m x i
  let (r,z) ← step e s g i c
  return (r,z,← transfer m r)

theorem issue_iff (pc : e.code[s.pc]? = some (g,i)) (supported : scalar g i) :
    (∃ x, issue e s m x = some (r,z,m')) ↔ Valid e s r z ∧ Transfer m r m' := by
  simp only [issue,Bind.bind,pc,supported,guard,↓reduceIte,Option.pure_def,Option.bind_some,Valid,
    Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨x,c,_,⟨r',z'⟩,st,b,tr,h1,h2,rfl⟩
    dsimp at h1 h2
    subst r' z'
    exact ⟨⟨_,st⟩,transfer_iff.mp tr⟩
  · rintro ⟨⟨c,st⟩,tr⟩
    obtain ⟨x,h⟩ := pick_complete supported st tr
    exact ⟨x,c,h,(r,z),st,_,transfer_iff.mpr tr,rfl,rfl,rfl⟩

end PtxSym.Block.Eval
