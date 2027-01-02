import SigabaNeoStd.GPU.PTX.Block.Issue
import SigabaNeoStd.GPU.PTX.Block.Meet

/-! # A scheduler for the interleaved semantics

A request names a lane and an ordinary instruction or a meeting. A request
cannot supply the value of a load or the contents of another lane's register.
The simulation works in both directions, including all enabled schedules. -/

namespace PtxSym.Block.Eval

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T : Type} {P : Machine T} {x y : State T} {t : T} {e : Env Reg Loc}
  {s z : Thread} {g : Guard Reg} {i : Instr Reg} {r : StepOut Loc}

def covers (line : Guard Reg × Instr Reg) : Bool :=
  match line with
  | (none, .bar (.imm 0) (.imm 0) .sync)
  | (none, .barWarp (.imm 4294967295))
  | (none, .shfl ..) | (none, .vote ..) => true
  | (g,i) => scalar g i

theorem scalar_free (hc : e.code[s.pc]? = some (g,i)) (hs : scalar g i) :
    ∀ sc, ¬reached e s sc := by
  unfold scalar at hs
  split at hs <;> try contradiction
  all_goals intro sc; cases sc <;> simp [reached,hc]

private theorem meet_mask {x : ℕ} {mt : Meet} {rest : List (List (Ev Loc))}
    {next : Option Thread} {m : Src Reg} (hm : i.mask = some m)
    (h : meetStep e s i x false mt rest next = some (r,z)) :
    (s.val e m).map (· % 2^32) = some full := by
  simp only [meetStep,hm,Bind.bind,Option.bind_some,Option.bind_eq_some_iff,Option.guard_eq_some'] at h
  obtain ⟨_,a,_,eq,_⟩ := h
  rw [a]
  exact congrArg some eq

private theorem single_scalar (hc : e.code[s.pc]? = some (g,i)) (cov : covers (g,i))
    (free : ∀ sc, ¬reached e s sc) (valid : Valid e s r z) : scalar g i := by
  simp only [Valid,hc] at valid
  obtain ⟨c,st⟩ := valid
  unfold covers at cov
  split at cov <;> rename_i eq <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  · exact (free .cta hc).elim
  · exact (free .warp hc).elim
  · exfalso
    apply free (.exchange .warp)
    simp only [reached,hc,Span.mask]
    unfold step Instr.step at st
    simp only [Guard.eval,Bind.bind,Option.bind_some,↓reduceIte,Option.bind_eq_some_iff] at st
    obtain ⟨_,_,_,_,_,_,_,_,h⟩ := st
    exact meet_mask rfl h
  · exfalso
    apply free (.exchange .warp)
    simp only [reached,hc,Span.mask]
    unfold step Instr.step at st
    simp only [Guard.eval,Bind.bind,Option.bind_some,↓reduceIte,Option.bind_eq_some_iff] at st
    obtain ⟨_,_,_,_,h⟩ := st
    exact meet_mask rfl h
  · exact cov

/-- The choice in a single request is ignored for deterministic instructions. -/
inductive Request where
  | single (choice : ℕ)
  | meet (scope : Block.Scope)

def advance [DecidableEq T] (people : Roster P) (x : State T) (t : T) :
    Request → Option (Move × State T)
  | .single a => do
    let (log,z,m') ← issue (P.env t) (x.thread t) x.mem a
    return (.single log, ⟨Function.update x.thread t z,m'⟩)
  | .meet sc => (people.meet x t sc).map (.meet sc,·)

variable [DecidableEq T] {people : Roster P} {req : Request} {a : Move}

theorem sound (h : advance people x t req = some (a,y)) : Next P x (t,a) y := by
  cases req with
  | single choice =>
    obtain ⟨⟨r,z,m⟩,one,eq⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    cases hc : (P.env t).code[(x.thread t).pc]? with
    | none => simp [issue,hc] at one
    | some line =>
      obtain ⟨g,i⟩ := line
      by_cases hs : scalar g i = true
      · obtain ⟨step,mem⟩ := (issue_iff hc hs).mp ⟨_,one⟩
        refine ⟨scalar_free hc hs,?_,mem,fun u hu => Function.update_of_ne hu _ _⟩
        simpa only [Function.update_self] using step
      · simp [issue,hc,hs,guard] at one
  | meet sc =>
    obtain ⟨_,v,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact people.meet_iff.mp v

def Supported (P : Machine T) := ∀ t, (P.env t).code.all covers = true

theorem complete (people : Roster P) (cov : Supported P) (h : Next P x (t,a) y) :
    ∃ req, advance people x t req = some (a,y) := by
  cases a with
  | meet sc => exact ⟨.meet sc,by simp [advance,people.meet_iff.mpr h]⟩
  | single r =>
    obtain ⟨free,st,tr,other⟩ := h
    cases hc : (P.env t).code[(x.thread t).pc]? with
    | none => simp [Valid,hc] at st
    | some line =>
      obtain ⟨g,i⟩ := line
      have hs := single_scalar hc (List.all_eq_true.mp (cov t) _ (List.mem_of_getElem? hc)) free st
      obtain ⟨a,ha⟩ := (issue_iff hc hs).mpr ⟨st,tr⟩
      have he : Function.update x.thread t (y.thread t) = y.thread := by
        funext u
        by_cases eq : u = t
        · simp [eq]
        · rw [Function.update_of_ne eq,other u eq]
      exact ⟨.single a,by simp [advance,ha,he]⟩

theorem advance_iff (people : Roster P) (cov : Supported P) :
    (∃ req, advance people x t req = some (a,y)) ↔ Next P x (t,a) y :=
  ⟨fun ⟨_,h⟩ => sound h,complete people cov⟩

theorem supported_launch (ℓ : KLaunch) (d : KDecoded) (h : d.body.all covers = true) :
    Supported (ℓ.prog d) := fun _ => h

end PtxSym.Block.Eval
