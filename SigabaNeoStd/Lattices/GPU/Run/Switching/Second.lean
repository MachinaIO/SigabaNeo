import SigabaNeoStd.Lattices.GPU.Run.Switching.Strips
import SigabaNeoStd.Lattices.GPU.Run.Switching.Up.InverseColumn
import SigabaNeoStd.Lattices.GPU.Run.Switching.Down.InverseColumn

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32000
set_option maxHeartbeats 1800000


/-! Phase 2 gathers one column tile from the previous grid snapshot,
executes the remaining six inverse stages, untwists the coefficients,
and writes their centered representatives back to scratch. -/

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}

def reverseRegs {m : Mode} (p : Param m) (L : Layout m) : Coop.Regs p.grid :=
  match m with
  | .up _ => Up.outerRegs p L
  | .down _ => Down.outerRegs p L

def secondCut : Mode → ℕ
  | .up _ => 984 | .down _ => 936

def secondStop : Mode → ℕ
  | .up _ => 1768 | .down _ => 1720

def savedColumn {m : Mode} (p : Param m) (t : GridId p) :=
  let j := t.2.val
  let q := p.q (p.invLimb t.1)
  [1024,Line.number j 1,Line.number j 2,Line.number j 3,
   Column.row j 0,Column.row j 1,Column.row j 2,Column.row j 3,
   Column.high j 0,Column.high j 1,Column.high j 2,Column.high j 3,q,shrw 64 q 1] ++
    match m with
    | .up _ => []
    | .down _ => [p.limb p.l 4,p.limb p.l 5]

theorem readSecond (D : Device p P x L) {y : State (GridId p)}
    (mem : Stable P y.mem) (hc : c.val < 4*p.rows)
    (h : Contains .column 3 c (p.localView x) y.mem) :
    Starts P c .column (strip .column 3 c) (secondInput p x c)
      (secondBegin m) (secondCut m) (post1 p L) (reverseRegs p L) y := by
  intro t s ht hs
  change t.1 = c at ht
  subst c
  let R := inputs (strip .column 3 t.1)
  have free : ∀ l, R l → ¬space "smem" t.1 l := by
    intro l a b
    exact a.elim b.free (fun h => h.heap t.1 b)
  have rd := afterLine D t hc h
  have save := putColumn (t := t) D
    (installed "smem" .column t.1 (secondInput p x t.1) y.mem)
  have wt (i : ℕ) (hi : i < 49168) := table_at (R := R) D mem t
    (p.inv_table t.1 hc) i hi (fun _ => Or.inl)
  have flag : (if 4*p.rows ≤ t.1.val then (1:UInt64) else 0) = 0 := ite_eq_right (by omega)
  have pos (r : Fin 8) := congrArg some (Column.pos_eq t.1 t.2 r).1
  have loc (r : Fin 8) := congrArg some (Column.location_eq L t r)
  have sha (r : Fin 8) := congrArg some (Column.shared_eq t.2 r)
  have liveAfter :=
    keepValues [p.q (p.invLimb t.1),Column.lo t.2] <|
    And.intro (congrArg some (Column.base_eq t.1 t.2 false)) <|
    keepValues (savedColumn p t) <| all8 pos <| all8 loc <| all8 sha <| expect (keep1 p L t)
  cases m with
  | up e =>
    refine block hs (D.codeEq t) (D.window t) 108 (stage2Input p x t)
      (eight (cell "smem" .column t.1) t.2) (reverseRegs p L t) rfl (freeCells t free .column) ?_
    ptx_trace And.intro (congrArg some flag) <| And.intro (wt 0 (by decide)) <|
      pair8 rd save <| And.intro (wt 0 (by decide)) liveAfter
  | down add =>
    refine block hs (D.codeEq t) (D.window t) 111 (stage2Input p x t)
      (eight (cell "smem" .column t.1) t.2) (reverseRegs p L t) rfl (freeCells t free .column) ?_
    ptx_trace And.intro (congrArg some flag) <| And.intro (wt 0 (by decide)) <|
      And.intro (wt 4 (by decide)) <| And.intro (wt 5 (by decide)) <|
      pair8 rd save <| And.intro (wt 0 (by decide)) liveAfter

theorem writeSecond (D : Device p P x L) (hc : c.val < 4*p.rows) :
    Finishes P c .column 3 (p.outerInv x c) (p.coeffView x) (secondStop m)
      (secondEnd m) (reverseRegs p L) (pre2 p L) := by
  intro t s M ht mem data hs
  change t.1 = c at ht
  subst c
  have rd := colShared (t := t) D data
  have wt := columnWeight (R := uses .column t.1) D mem t
    (p.inv_table t.1 hc) (fun _ => Or.inl)
  have wr := saveSecond D M t hc
  have replay := four8 (wt 40976 (by decide)) rd (wt 32784 (by decide)) wr (expect (pre2 p L t))
  cases m with
  | up e =>
    refine block hs (D.codeEq t) (D.window t) 136 (stage2Output p x t)
      (eight (globalCell .column 3 t.1) t.2) (pre2 p L t) rfl (freeStrip 3 rfl t .column) ?_
    ptx_trace replay
  | down add =>
    refine block hs (D.codeEq t) (D.window t) 192 (stage2Output p x t)
      (eight (globalCell .column 3 t.1) t.2) (pre2 p L t) rfl (freeStrip 3 rfl t .column) ?_
    ptx_trace replay

theorem second (D : Device p P x L) {y : State (GridId p)}
    (stable : Stable P y.mem) (init : At c y (secondBegin m) (post1 p L))
    (data : c.val < 4*p.rows → Contains .column 3 c (p.localView x) y.mem) :
    Result P c (secondRoute p c) 3 (p.coeffView x) (secondEnd m) (pre2 p L) y := by
  unfold secondRoute
  split
  · rename_i hc
    have chain : Chain p P x L .column true (Tile.order .column true)
        (secondCut m+1) (secondStop m) (reverseRegs p L) (reverseRegs p L) := by
      cases m
      · exact Up.ditColumn
      · exact Down.ditColumn
    exact Result.through (start := secondCut m) (inv := true) D rfl (fun _ => hc)
      (fun _ h => h.heap _) (by cases m <;> rfl) (by cases m <;> rfl) init stable
      (readSecond D stable hc (data hc)) chain (writeSecond D hc)
  · exact inactive2 D init (by assumption)

end SigabaNeo.Lattices.GPU.Switching
