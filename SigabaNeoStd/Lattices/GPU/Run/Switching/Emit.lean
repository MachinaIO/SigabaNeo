import SigabaNeoStd.Lattices.GPU.Run.Switching.Fetch
import SigabaNeoStd.Lattices.GPU.Run.Switching.Up.ForwardColumn
import SigabaNeoStd.Lattices.GPU.Run.Switching.Down.ForwardColumn

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000


namespace Lift

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}


/-! Consume a reduced magnitude, restore its sign in the destination
limb, multiply by the twist, and retain the global indices and shared
pointers used by the store following the next six stages. -/

def transformRegs {m : Mode} (p : Param m) (L : Layout m) : Coop.Regs p.grid :=
  match m with
  | .up _ => Up.forwardRegs p L
  | .down _ => Down.forwardRegs p L

def progress (p : Param m) (L : Layout m) (t : GridId p) (r : ℕ) :=
  if r < 8 then currentRegs p L t r else transformRegs p L t

def reload (m : Mode) (r : ℕ) : Bool :=
  match m with
  | .up _ => r == 6
  | .down _ => 4 ≤ r && r ≤ 6

def loads (p : Param m) (L : Layout m) (t : GridId p) (r : ℕ) :=
  let j := p.col t.1
  let k := Tile.column.pos t.1 (pid t.2 r)
  (if reload m r then [u L.scratchAddr] else []) ++ [p.limb j (24592+k),p.limb j (16400+k)] ++
    if r = 7 then [p.q j] else []

def kept (p : Param m) (t : GridId p) :=
  let j := t.2.val
  [p.q (p.col t.1),Column.col t.1 j,Column.lo j,1024,
   Line.number j 0,Line.number j 1,Line.number j 2,Line.number j 3,
   Column.row j 0,Column.row j 1,Column.row j 2,Column.row j 3,
   Column.high j 0,Column.high j 1,Column.high j 2,Column.high j 3]

def converted (p : Param m) (x : Data) (t : GridId p) (r : ℕ) :=
  let j := p.col t.1
  let k := Tile.column.pos t.1 (pid t.2 r)
  (machine false).mul (p.q j) (lifted (termAt p x t r) (p.q j))
    (p.limb j (16400+k)) (p.limb j (24592+k))

theorem converted_eq (p : Param m) (x : Data) (t : GridId p) (r : ℕ) :
    converted p x t r = p.twisted x t.1 (pid t.2 r) := by
  simp only [converted,machine_eq,lifted_eq]
  rfl

theorem orLast (r : ℕ) {A B : Prop} (a : A) (b : B) :
    if r = 7 then A else B := by split <;> assumption

variable {M N : Mem}

theorem save (D : Device p P x L) (data : holds "smem" .column t.1 (p.twisted x t.1) N)
    (r : Fin 8) :
    Store (P.env t) N (.sp .shared) 8 (low32 (Column.shared t.2 r)).toNat
      (converted p x t r).toNat (cell "smem" .column t.1 (pid t.2 r)) := by
  rw [converted_eq];exact putColumn (t := t) D data r

theorem free {l : Loc} (h : readSet p t l) : ¬space "smem" t.1 l :=
  fun b => h.elim b.free (fun s => strip.heap s _ b)

theorem emit (D : Device p P x L) (mem : Stable P M)
    (data : holds "smem" .column t.1 (p.twisted x t.1) N)
    (r : Fin 8) (hs : Abs s (site m r).donePC (endRegs p x L t r)) :
    ∃ z, Lane P t (readSet p t) M N s z (cell "smem" .column t.1 (pid t.2 r)) ∧
      Abs z (before m (r.val+1)) (progress p L t (r.val+1)) := by
  have inc : ∀ l, ro 1 l → readSet p t l := fun _ => Or.inl
  have wt := columnWeight D mem t (p.col_table t.1) inc
  have q := table_at D mem t (p.col_table t.1) 0 (by decide) inc
  have ptr := mem.load (t := t) inc (D.heap t).param3
  have sha (i : Fin 8) := congrArg some (Column.shared_eq t.2 i)
  have tail := And.intro q <|
    keepValues (kept p t) <| And.intro (congrArg some (quarter (p.grid32 t.1))) <|
    keepValues (each t.2 (fun i => u (Tile.column.pos t.1 i))) <| all8 sha <|
    expect (pairRegs p L t)
  have proof := optional (reload m r = true) ptr <|
    And.intro (wt 24592 (by decide) r) <| And.intro (wt 16400 (by decide) r) <|
    And.intro (save (t := t) D data r) <|
    orLast r tail (expect (currentRegs p L t (r.val+1)))
  let n := before m (r.val+1) - (site m r).donePC
  have eq : (site m r).donePC + n = before m (r.val+1) := by cases m <;> fin_cases r <;> rfl
  have step : ∃ z, Lane P t (readSet p t) M N s z (written [cell "smem" .column t.1 (pid t.2 r)]) ∧
      Abs z ((site m r).donePC+n) (progress p L t (r.val+1)) := by
    refine block hs (D.codeEq t) (D.window t) n (loads p L t r) [cell "smem" .column t.1 (pid t.2 r)]
      (progress p L t (r.val+1)) ?_ ?_ ?_
    · cases m <;> fin_cases r <;> rfl
    · intro l h r0
      exact free r0 (cell.space (h.resolve_right (fun e => e.elim)))
    · cases m <;> fin_cases r <;> ptx_trace proof
  simpa only [eq,written,blank,or_false] using step

end Lift

end SigabaNeo.Lattices.GPU.Switching
