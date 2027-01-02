import SigabaNeoStd.GPU.PTX.Block.Segment
import SigabaNeoStd.GPU.PTX.Block.VectorWrite

/-!
# Verification conditions for straight-line PTX

Only live registers have to be supplied at a cut. A missing source operand
fails the check. An arithmetic instruction requires an exact result in the
Lachesis model, regardless of the size of the intermediate register.
-/

namespace PtxSym.Block.Scalar

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T : Type} {P : Machine T} {t : T} {e : Env Reg Loc}
  {s v : Thread} {R W : Loc → Prop} {M N : Mem}

/-- The physical state may contain additional registers which are dead at
the entry to this sequence. -/
structure Live (s v : Thread) : Prop where
  pc : s.pc = v.pc
  safe : s.fault = false
  reg : ∀ r n, v.regs r = some n → s.regs r = some n

theorem Live.refl (h : s.fault = false) : Live s s := ⟨rfl,h,fun _ _ => id⟩

theorem Live.update (h : Live s v) (d : Reg) (n : ℕ) : Live (s.set d n) (v.set d n) := by
  refine ⟨h.pc,h.safe,fun r a => ?_⟩
  simp only [TState.set]
  split
  · exact id
  · exact h.reg r a

theorem Live.adv (h : Live s v) : Live s.adv v.adv :=
  ⟨congrArg Nat.succ h.pc,h.safe,h.reg⟩

theorem Live.jump (h : Live s v) (pc : ℕ) : Live {s with pc} {v with pc} :=
  ⟨rfl,h.safe,h.reg⟩

theorem Live.src (h : Live s v) {a : Src Reg} {n : ℕ}
    (ha : v.val e a = some n) : s.val e a = some n := by
  cases a with
  | reg r => exact h.reg r _ ha
  | imm _ | shared _ => exact ha
  | disp r w k =>
    cases hx : v.regs r with
    | none => simp [TState.val,hx] at ha
    | some x => simpa only [TState.val,hx,h.reg _ _ hx] using ha

theorem Live.args (h : Live s v) {args : List (Src Reg)} {ns : List ℕ}
    (ha : args.mapM (v.val e) = some ns) : args.mapM (s.val e) = some ns :=
  List.mapM_eq_some_iff_forall₂.mpr ((List.mapM_eq_some_iff_forall₂.mp ha).imp
    fun _ _ h' => h.src h')

theorem Live.guard (h : Live s v) {g : Guard Reg} {b : Bool}
    (hg : g.eval e v = some b) : g.eval e s = some b := by
  rcases g with _|⟨r,p⟩
  · exact hg
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hg
  exact Option.map_eq_some_iff.mpr ⟨x,h.src hx,rfl⟩

def unpack (s : Thread) (w : ℕ) (ds : List Reg) (x : ℕ) : Thread :=
  (ds.zipIdx.foldl (fun t (d,i) => t.set d (bits x (i*w) w)) s).adv

theorem Live.unpack (h : Live s v) (w : ℕ) (ds : List Reg) (x : ℕ) :
    Live (Scalar.unpack s w ds x) (Scalar.unpack v w ds x) := by
  apply Live.adv
  generalize ds.zipIdx = ls
  induction ls generalizing s v with
  | nil => exact h
  | cons head tail ih => exact ih (h.update _ _)

theorem Live.vector (h : Live s v) (ds : List Reg) (vs : List UInt64) :
    Live (putRegs s ds (choices vs)).adv (putRegs v ds (choices vs)).adv := by
  apply Live.adv
  unfold putRegs
  generalize ds.zip (choices vs) = ls
  induction ls generalizing s v with
  | nil => exact h
  | cons head tail ih => exact ih (h.update _ _)

theorem unpack_step {w x : ℕ} {ds : List Reg} {a : Src Reg}
    (safe : s.fault = false)
    (line : (P.env t).code[s.pc]? = some (none,.unpack w ds a))
    (read : s.val (P.env t) a = some x) :
    Segment P t R W M s M (unpack s w ds x) := by
  apply Segment.plain
  refine Lane.pure (fun sc => by cases sc <;> simp [reached,line]) ?_
  simp [Valid,line,Lachesis.step,Instr.step,safe,Guard.eval,read,unpack,recPure]

theorem alu_step {o : AluOp} {d : Reg} {args : List (Src Reg)} {ns : List ℕ}
    (safe : s.fault = false)
    (line : (P.env t).code[s.pc]? = some (none,.alu o d args))
    (arity : args.length = o.arity)
    (read : args.mapM (s.val (P.env t)) = some ns)
    (determined : o.unspec ns = none) :
    Segment P t R W M s M (s.set d (o.apply ns)).adv := by
  exact .plain (.pure (fun sc => by cases sc <;> simp [reached,line])
    (ptx_step_alu safe line arity read determined))

def jump (s : Thread) (b : Bool) (dst : ℕ) : Thread :=
  if b then {s with pc := dst} else s.adv

theorem Live.branch (h : Live s v) (b : Bool) (dst : ℕ) :
    Live (Scalar.jump s b dst) (Scalar.jump v b dst) := by
  cases b
  · exact h.adv
  · exact h.jump _

theorem branch_step {g : Guard Reg} {dst : ℕ} {b : Bool}
    (safe : s.fault = false) (line : (P.env t).code[s.pc]? = some (g,.bra dst))
    (read : g.eval (P.env t) s = some b) :
    Segment P t R W M s M (jump s b dst) := by
  apply Segment.plain
  refine Lane.pure (fun sc => by cases sc <;> simp [reached,line]) ?_
  cases b
  · exact ptx_step_bra_fall safe line read
  · exact ptx_step_bra_taken safe line read

/-- A byte image immediately after a store, with its exact effect. -/
def Written (W : Loc → Prop) (M N : Mem) (post : (Loc → Prop) → Prop) : Prop :=
  ∃ U, post U ∧ (∀ l, U l → W l) ∧ (∀ l, ¬U l → M l = N l)

theorem store_step {sp : Win} {w n val : ℕ} {a b : Src Reg}
    (safe : s.fault = false) (line : (P.env t).code[s.pc]? = some (none,.st .weak sp w a [b]))
    (addr : s.val (P.env t) a = some n) (read : s.val (P.env t) b = some val)
    (out : Written W M N (Store (P.env t) N sp w n val)) :
    Segment P t R W M s N s.adv := by
  obtain ⟨_,store,sub,eq⟩ := out
  exact .write (.store safe line addr read store) sub eq

theorem vector_step {sp : Win} {w n : ℕ} {a : Src Reg} {xs : List (Src Reg)} {vs : List ℕ}
    (safe : s.fault = false) (line : (P.env t).code[s.pc]? = some (none,.st .weak sp w a xs))
    (addr : s.val (P.env t) a = some n) (read : xs.mapM (s.val (P.env t)) = some vs)
    (bounded : ∀ v ∈ vs, v < 2^64)
    (out : Written W M N (WriteVector (P.env t) N sp w n (vs.map UInt64.ofNat))) :
    Segment P t R W M s N s.adv := by
  obtain ⟨_,store,sub,eq⟩ := out
  refine .write (.storeVector safe line addr ?_ ?_ store) sub eq
  · rw [read,List.map_map]
    congr 1
    exact (List.map_congr_left (g := id) (l := vs) (f := UInt64.toNat ∘ UInt64.ofNat)
      fun x hx => by simp; exact bounded x hx).trans
      (List.map_id _) |>.symm
  · rw [List.length_map]
    exact (List.mapM_eq_some_iff_forall₂.mp read).length_eq

end PtxSym.Block.Scalar
