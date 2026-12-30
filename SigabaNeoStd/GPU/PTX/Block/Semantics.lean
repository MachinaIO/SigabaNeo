import SigabaNeoStd.GPU.PTX.Block.Parallel
import SigabaNeoStd.GPU.PTX.Exec

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! Sequentially consistent interleavings for PTX with full CTA and warp
barriers. All ordinary instructions go through Lachesis.Valid, with the
original byte locations and alignment checks. A barrier is one simultaneous
transition of its participants. There is no assumption of warp lockstep. -/

abbrev Machine (T : Type) := Prog T Nat Nat Loc Reg
abbrev Thread := TState Reg

structure State (T : Type) where
  thread : T → Thread
  mem : Mem

inductive Scope where
  | warp
  | cta
  deriving DecidableEq

inductive Move where
  | single (r : StepOut Loc)
  | meet (scope : Scope)

abbrev Event (T : Type) := T × Move

variable {T : Type} {P : Machine T}

def initial (P : Machine T) : State T := ⟨fun t => (P.env t).start, P.init⟩

/-- Ordered little-endian elements of a scalar or vector memory operation.
A successful load has initialized numeric bytes. -/
inductive Access : Mem → List (Ev Loc) → Mem → Prop
  | nil {m : Mem} : Access m [] m
  | load {m : Mem} {ls : List Loc} {v : ℕ} {es : List (Ev Loc)} {m' : Mem}
      (hv : v < 2 ^ (8 * ls.length))
      (read : ∀ j l, ls[j]? = some l → m l = .num (bits v (8*j) 8))
      (next : Access m es m') :
      Access m (.acc ⟨ls, .read .weak .ret (.num v)⟩ :: es) m'
  | store {m : Mem} {ls : List Loc} {v : ℕ} {es : List (Ev Loc)} {m' : Mem}
      (unique : ls.Nodup) (next : Access (upd m ls v) es m') :
      Access m (.acc ⟨ls, .write .weak v⟩ :: es) m'

  | add32 {m : Mem} {ls : List Loc} {old delta : ℕ}
      (len : ls.length = 4) (unique : ls.Nodup) (bound : old < 2^32)
      (read : ∀ j l, ls[j]? = some l → m l = .num (bits old (8*j) 8)) :
      Access m [.acc ⟨ls, .rmw (.strong (.acquire,.release) .gpu)
        (.atom (.alu (.add 32) delta) 4) (some .ret) (.num old)⟩]
        (upd m ls ((old + delta) % 2^32))

inductive Transfer (m : Mem) : StepOut Loc → Mem → Prop
  | pure : Transfer m recPure m
  | exit : Transfer m recExit m
  | memory {es m'} (h : Access m es m') : Transfer m ⟨[es], []⟩ m'

  /-- A recognized polling loop can advance exactly when its final acquire
  observes an exit value. Failed polls are stuttering steps. -/
  | poll32 {ls : List Loc} {v : ℕ} {c : Cond} (len : ls.length = 4)
      (bound : v < 2^32) (read : ∀ j l, ls[j]? = some l → m l = .num (bits v (8*j) 8))
      (ready : c.eval (.num v) = some true) :
      Transfer m ⟨[[.acc ⟨ls, .read (.strong .acquire .gpu) .ret (.num v)⟩],
        [.acc ⟨ls, .read (.strong .acquire .gpu) (.wait c) (.num v)⟩]], []⟩ m

/-- The access footprint of one memory element in a local certificate. -/
def within (R W : Loc → Prop) : Ev Loc → Prop
  | .acc ⟨ls, .read .weak .ret _⟩ => ∀ l ∈ ls, R l
  | .acc ⟨ls, .write .weak _⟩ => ∀ l ∈ ls, W l
  | .acc ⟨ls, .read (.strong .acquire .gpu) _ _⟩ => ∀ l ∈ ls, R l
  | .acc ⟨ls, .rmw (.strong (.acquire,.release) .gpu) _ _ _⟩ => ∀ l ∈ ls, R l ∧ W l
  | .exit => True
  | _ => False

def fits (R W : Loc → Prop) (r : StepOut Loc) : Prop :=
  ∀ es ∈ r.own, ∀ e ∈ es, within R W e

def reached (e : Env Reg Loc) (s : Thread) : Scope → Prop
  | .cta => e.code[s.pc]? = some (none, .bar (.imm 0) (.imm 0) .sync)
  | .warp => e.code[s.pc]? = some (none, .barWarp (.imm 4294967295))

def part (P : Machine T) (sc : Scope) (t u : T) : Prop :=
  P.cta u = P.cta t ∧ (sc = .cta ∨ (P.env u).tid / 32 = (P.env t).tid / 32)

theorem part_self (P : Machine T) (sc : Scope) (t : T) : part P sc t t :=
  ⟨rfl, .inr rfl⟩

def resume (s : Thread) : Thread := { s.adv with meets := s.meets + 1 }

/-- One hardware instruction of one lane, or a collective of all and only
the lanes in a warp/CTA. The event's index merely names a participant. -/
def Next (P : Machine T) (x : State T) (a : Event T) (y : State T) : Prop :=
  match a.2 with
  | .single r =>
    (∀ sc, ¬ reached (P.env a.1) (x.thread a.1) sc) ∧
    Valid (P.env a.1) (x.thread a.1) r (y.thread a.1) ∧
    Transfer x.mem r y.mem ∧ (∀ u, u ≠ a.1 → y.thread u = x.thread u)
  | .meet sc =>
    y.mem = x.mem ∧
    (∀ u, part P sc a.1 u →
      (x.thread u).fault = false ∧ reached (P.env u) (x.thread u) sc ∧
      y.thread u = resume (x.thread u)) ∧
    (∀ u, ¬ part P sc a.1 u → y.thread u = x.thread u)

def level : Move → ℕ
  | .single _ => 0
  | .meet .warp => 1
  | .meet .cta => 2

structure Agreement (g : T → Prop) (R : Loc → Prop) (x y : State T) : Prop where
  threads : ∀ t, g t → x.thread t = y.thread t
  bytes : ∀ l, R l → x.mem l = y.mem l

variable {g : T → Prop} {R W : Loc → Prop} {x y z : State T}

theorem Agreement.refl (x : State T) : Agreement g R x x := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem Agreement.trans (h : Agreement g R x y) (h' : Agreement g R y z) :
    Agreement g R x z :=
  ⟨fun t ht => (h.threads t ht).trans (h'.threads t ht),
    fun l hl => (h.bytes l hl).trans (h'.bytes l hl)⟩

def effect (g : T → Prop) (R W : Loc → Prop) (x : State T) (a : Event T) (y : State T) : Prop :=
  Agreement (fun t => ¬ g t) (fun l => ¬ W l) x y ∧
    match a.2 with | .single r => fits R W r | .meet _ => True

/-- The environment must preserve the registers of the subgroup and the
memory it owns, which includes bytes still to be produced. -/
def rule (P : Machine T) (g : T → Prop) (rank : ℕ) (R W : Loc → Prop) :
    Rule (State T) (Event T) where
  edge := Next P
  permits := fun a => g a.1 ∧ level a.2 ≤ rank
  rely := Agreement g (fun l => R l ∨ W l)
  effect := effect g R W

def writable (P : Machine T) (n : ℕ) : Loc → Prop
  | .heap k _ => isWritableAllocIdx n k = true
  | l@(.byte _ (some (_, none)) _) => P.space l = .shared
  | l@(.byte _ (some (_, some _)) _) => P.space l = .local
  | _ => False

def Ended (P : Machine T) (x : State T) : Prop :=
  ∀ t, (x.thread t).pc = (P.env t).code.length ∧ (x.thread t).fault = false

theorem Ended.stopped (h : Ended P x) (a : Event T) (y : State T) : ¬ Next P x a y := by
  obtain ⟨t,r⟩ := a
  have ht : (P.env t).code[(x.thread t).pc]? = none :=
    List.getElem?_eq_none (h t).1.ge
  cases r with
  | single r =>
    intro hn
    have hv := hn.2.1
    simp only [Valid, ht] at hv
  | meet sc =>
    intro hn
    have hv := (hn.2.1 t (part_self _ _ _)).2.1
    cases sc <;> simp [reached, ht] at hv

def Readback (x : State T) {n : ℕ} (sizes : Fin n → ℕ) (status : UInt32)
    (views : Fin n → ByteArray) : Prop :=
  (∀ j < 4, x.mem (.heap 5 j) = .num (bits status.toNat (8*j) 8)) ∧
  ∀ i, (views i).size = sizes i ∧ ∀ j < sizes i,
    x.mem (.heap (6+i.val) j) = .num ((views i).data.getD j 0).toNat

/-- All schedules make progress to the postcondition. An inductive
certificate rules out infinite paths even when a choice made by an atomic
operation changes the number of ordinary steps left to execute. -/
inductive Total (P : Machine T) (n : ℕ) (post : State T → Prop) : State T → Prop where
  | done {x : State T} (result : post x) : Total P n post x
  | more {x : State T} (enabled : ∃ a y, Next P x a y)
      (safe : ∀ a y, Next P x a y → effect (fun _ => True) (fun _ => True) (writable P n) x a y)
      (go : ∀ a y, Next P x a y → Total P n post y) :
      Total P n post x

/-- Every schedule terminates without blocking, at exactly this readback.
No step may write a read-only buffer, even if it would restore the old value. -/
def Executes (P : Machine T) {n : ℕ} (sizes : Fin n → ℕ) (status : UInt32)
    (views : Fin n → ByteArray) : Prop :=
  Total P n (fun x => Ended P x ∧ Readback x sizes status views) (initial P)

/-- Same artifact, launch, alignment and placement quantification as the
other PTX semantics, with an interleaving model for full barriers. -/
def semantics : RelationalSemantics PtxProgram where
  decode := decodePtx
  Terminates := fun prog launch params numIn numOut inViews inAligns coins
                    outSizes outAligns scratchBytes allowedAliases status outViews =>
    ∃ cfg : PtxLaunchConfig,
      launch = some cfg ∧
      cfg.gridX.toNat > 0 ∧ cfg.gridY.toNat > 0 ∧ cfg.gridZ.toNat > 0 ∧
      cfg.blockX.toNat > 0 ∧ cfg.blockY.toNat > 0 ∧ cfg.blockZ.toNat > 0 ∧
      ∀ (L : PtxHeapLayout numIn numOut),
        AdmissiblePtxLayout params.length (fun i => (inViews i).size) inAligns
          outSizes outAligns scratchBytes coins.size allowedAliases L →
        ∀ (initScratch : ℕ → Option (Fin 256)) (initOut : Fin numOut → ℕ → Option (Fin 256)),
          let ℓ := abiLaunch cfg params inViews coins outSizes scratchBytes L initScratch initOut
          ℓ.Admits prog.decoded ∧ Executes (ℓ.prog prog.decoded) outSizes status outViews

end PtxSym.Block
