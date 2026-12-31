import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPostFinish
import SigabaNeoStd.GPU.PTX.Block.MaximumLast
import SigabaNeoStd.GPU.PTX.Block.LaneSet

/-!
# The departure of a lane of `gadget_kernel` as a singleton group

A lane that arrives at instruction 5019 leaves the kernel in one of three
ways. Each of them is a run of the singleton group of the lane next to the
other lanes, which may raise the status word of the output at any time.

* A lane other than the first of its coefficient exits and writes nothing.
* A leader with verdict zero writes its rows and reports nothing.
* A leader with verdict one raises the status word to at least its status,
  clears its words of the gadget rows and writes its rows.

The memory on arrival is arbitrary. The rows that a leader writes may
overlap the bytes that it reads, so the last segment of a leader is not
required to leave its inputs alone.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Departure
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id machine lane Input Bounded statusIndex)
open Maximum (Path)

variable {p : Params} {t : Id p} {x : State (Id p)} {R S W : WriteSet} {M L N K : Mem}
  {s z : Thread} {ρ τ : SymRegs} {tgt ap : ℕ → ℕ} {st n cap : ℕ} {c flag : UInt64}
  {result : Id p → ℕ}

/-! ## Reusable steps -/

/-- A lane depends only on the bytes that it reads. It runs from every memory
that agrees with its own on these bytes, under any larger read set. -/
theorem rebase {T : Type} {P : Machine T} {t : T} {R S W : Loc → Prop} {M L N : Mem}
    {s z : Thread} (h : Lane P t S M N s z W) (same : ∀ l, S l → L l = M l)
    (sub : ∀ l, S l → R l) : Lane P t R L N s z W :=
  Spec.inputs (Spec.change h (a := ⟨fun _ => s,L⟩) (b := ⟨fun _ => z,N⟩)
    ⟨fun _ _ => rfl,fun l hl => (same l hl).symm⟩ (Agreement.refl _)) sub

/-- The registers that the epilogue of a failed leader reads survive the
status block. -/
theorem destination (k : Status.Keeps (Context.complete t c flag) τ) :
    Live τ (Context.destination t) :=
  ⟨k.get (by decide) rfl,k.get (by decide) rfl,k.get (by decide) rfl,k.get (by decide) rfl,
    trivial⟩

/-- Bytes that a failed leader reads before its atomic maximum: the pointer
arguments, and the status word of the proposal when the target word is in
range. -/
def armed (p : Params) (c : UInt64) : WriteSet :=
  fun l => Post.globals l ∨ (c = 0 ∧ p.draw.field 4 statusIndex l)

/-- The thread states of a lane after an atomic maximum on the status word
issued from the state `a`, one for each old status. -/
def Returned (p : Params) (a : Thread) (z : Thread) :=
  ∃ old : Fin (2^(8*(Status.status p).n)), z = (a.set 4506 old.val).adv

theorem returned_finite (a : Thread) : Set.Finite {z | Returned p a z} :=
  (Set.finite_range fun old : Fin (2^(8*(Status.status p).n)) =>
    (a.set 4506 old.val).adv).subset (by
      rintro _ ⟨old,rfl⟩
      exact ⟨old,rfl⟩)

/-- Instructions 5019 to 5036 of a leader with verdict one on an arbitrary
memory `M` that holds the pointer arguments and, for a target word in range,
the status word of the proposal. The lane writes nothing, contributes
`verdict c st` to the status word and continues from one of finitely many
states at instruction 5037. -/
theorem report (h : Input p tgt st ap) (fit : p.out.Fits p.heap n)
    (hn : Status.outBytes ≤ n) (ro : ∀ n i, R (.byte n none i))
    (hr : c = 0 → ∀ l, p.draw.field 4 statusIndex l → R l)
    (init : ∀ n i, M (.byte n none i) = (machine p).init (.byte n none i))
    (field : c = 0 → ∀ l, p.draw.field 4 statusIndex l → M l = (machine p).init l)
    (hs : Abs s 5019 (Context.complete t c 1)) (lead : lane t = 0) :
    ∃ a σ, Abs a 5036 σ ∧ Status.Armed p (Context.complete t c 1) σ (Status.verdict c st) ∧
      Path (machine p) t (Status.status p) R M N (Returned p a) s blank
        (Status.verdict c st) := by
  obtain ⟨a,σ,run,ha,k⟩ := Status.arm (R := armed p c) (N := N) h
    (fun n i => .inl ⟨n,i,rfl⟩) hs rfl lead rfl rfl (fun hc l hl => .inr ⟨hc,hl⟩)
  have run : Lane (machine p) t R M N s a blank := rebase run
    (by
      rintro l (⟨n,i,rfl⟩|⟨hc,hl⟩)
      · exact init n i
      · exact field hc l hl)
    (by
      rintro l (⟨n,i,rfl⟩|⟨hc,hl⟩)
      · exact ro n i
      · exact hr hc l hl)
  have lt := Status.verdict_lt c (Entry.status_lt h)
  have path : Path (machine p) t (Status.status p) R M N (Returned p a) s blank
      (max (Status.verdict c st) 0) :=
    .before run (Path.update (dest := 4506) (ptr := .disp 4505 64 0) (src := .reg 4497) ha.1
      (Status.atomLine ha) (Status.atomPointer ha k) (Status.atomValue ha k lt) lt
      (Status.word fit h.admit hn t) fun old => .done ⟨old,rfl⟩)
  rw [Nat.max_zero] at path
  exact ⟨a,σ,ha,k,path⟩

/-! ## The three departures -/

/-- A lane other than the first of its coefficient, for any range flag and
verdict: it exits without touching memory. -/
theorem follower (hs : Abs (x.thread t) 5019 (Context.complete t c flag)) (ne : lane t ≠ 0)
    (zero : result t = 0) (apart : ∀ l, (Status.status p).owns l → ¬R l)
    (le : result t ≤ cap) :
    Maximum.Run (machine p) (· = t) 0 (Status.status p) cap result R blank x N := by
  obtain ⟨z,run,hz⟩ := Status.retire (R := blank) (N := N) hs rfl ne
  have run : Lane (machine p) t R x.mem N (x.thread t) z blank :=
    rebase run (fun _ hl => hl.elim) (fun _ hl => hl.elim)
  refine Path.run ?_ (fun _ hl => hl.elim) (fun _ hl => hl.elim) apart le
  rw [zero]
  exact .plain run hz

/-- A leader with verdict zero: it serves all 31 rows from the memory on
arrival and exits. -/
theorem success (h : Bounded p) (hw : p.work.addr < 2^64) (ro : ∀ n i, R (.byte n none i))
    (rd : ∀ l, Post.source t l → R l)
    (init : ∀ n i, x.mem (.byte n none i) = (machine p).init (.byte n none i))
    (hs : Abs (x.thread t) 5019 (Context.complete t 0 0)) (lead : lane t = 0)
    (d : Post.Data t x.mem N) (zero : result t = 0)
    (sep : ∀ l, Post.both t l → ¬(Status.status p).owns l)
    (apart : ∀ l, (Status.status p).owns l → ¬R l) (le : result t ≤ cap) :
    Maximum.Run (machine p) (· = t) 0 (Status.status p) cap result R (Post.both t) x N := by
  refine Path.last (H := (· = x.thread t)) ?_ (Set.finite_singleton _) ?_ sep apart le
  · rw [zero]
    exact .done rfl
  · rintro _ rfl
    exact Post.success h hw ro rd init hs lead d

/-- A leader with verdict one: it raises the status word of the output to at
least `verdict c st`, clears its words of the gadget rows, serves all 31 rows
from the memory `K` with the cleared words and exits. `K` is the memory on
arrival outside the cleared words. -/
theorem failure (h : Input p tgt st ap) (hw : p.work.addr < 2^64)
    (fit : p.out.Fits p.heap n) (hn : Status.outBytes ≤ n)
    (ro : ∀ n i, R (.byte n none i))
    (hr : c = 0 → ∀ l, p.draw.field 4 statusIndex l → R l)
    (rd : ∀ l, Post.source t l → R l)
    (init : ∀ n i, x.mem (.byte n none i) = (machine p).init (.byte n none i))
    (field : c = 0 → ∀ l, p.draw.field 4 statusIndex l → x.mem l = (machine p).init l)
    (hs : Abs (x.thread t) 5019 (Context.complete t c 1)) (lead : lane t = 0)
    (d : Post.Data t K N)
    (zeros : ∀ i < Row.count, p.out.initialized K 8 (Row.word t i) 0)
    (keep : ∀ l, ¬Clear.cleared t l → K l = x.mem l)
    (value : result t = Status.verdict c st)
    (sep : ∀ l, Post.both t l → ¬(Status.status p).owns l)
    (apart : ∀ l, (Status.status p).owns l → ¬R l) (le : result t ≤ cap) :
    Maximum.Run (machine p) (· = t) 0 (Status.status p) cap result R (Post.both t) x N := by
  obtain ⟨a,σ,ha,k,path⟩ := report (R := R) (N := N) h fit hn ro hr init field hs lead
  refine Path.last (H := Returned p a) ?_ (returned_finite a) ?_ sep apart le
  · rw [value]
    exact path
  · rintro _ ⟨old,rfl⟩
    obtain ⟨set,keeps⟩ := Status.returned ha k old.isLt
    exact Post.failure h.bounded hw ro rd init set (destination keeps) d zeros keep

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Departure
