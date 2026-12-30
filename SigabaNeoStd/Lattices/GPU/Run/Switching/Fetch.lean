import SigabaNeoStd.Lattices.GPU.Run.Switching.Remainder

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000


namespace Lift

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}


/-! Each lane reads the same selected column from its input row.
Only the first block of instructions loads the destination modulus. -/

def selected (p : Param m) (c : ℕ) := strip .column 3 (p.readBlock c)
def readSet (p : Param m) (t : GridId p) := inputs (selected p t.1)

def assemble (t : GridId p) (r : ℕ) :=
  if r = 0 then Column.base t.1 t.2 true else Column.col t.1 t.2

def location (t : GridId p) (r : ℕ) :=
  let c := assemble t r
  let h := Column.high t.2 r
  low32 (low32 (if r = 0 then c ||| h else c+h))

def pointer (p : Param m) (L : Layout m) (t : GridId p) (r : ℕ) :=
  u L.scratchAddr + shl64 (bias p t + location t r) 3

theorem assembled (t : GridId p) (r : Fin 8) :
    assemble t r = Column.col t.1 t.2 := by
  unfold assemble
  split
  · exact Column.base_eq _ _ _
  · rfl

theorem locate (t : GridId p) (r : Fin 8) :
    location t r = pos t r := by
  rw [location,assembled t r]
  split
  · exact (Column.pos_eq _ _ _).2.2
  · exact (Column.pos_eq _ _ _).2.1

theorem pointer_eq (p : Param m) (L : Layout m) (t : GridId p) (r : Fin 8) :
    pointer p L t r =
      address (u L.scratchAddr) (Tile.column.word (p.readBlock t.1) (pid t.2 r)) := by
  have row := p.row_le t.1
  have := Tile.column.pos_lt t.1 (pid8_lt t.2 r.isLt)
  rw [pointer,locate t r,bias,show (8192:UInt64) = u 8192 by rfl,
    wide_eq (by omega) (by decide),pos,← UInt64.ofNat_add,shift8 (by omega),
    Dimensions.readBlock,Tile.column_shift,Nat.mul_comm (p.row t.1)]
  rfl

def values (p : Param m) (x : Data) (t : GridId p) (r : ℕ) :=
  [termAt p x t r] ++ if r = 0 then [p.q (p.col t.1)] else []

theorem optional (b : Prop) [Decidable b] {A B : Prop} (a : A) (k : B) :
    if b then A ∧ B else B := by
  split
  · exact ⟨a,k⟩
  · exact k

variable {M N : Mem}

theorem fetch (D : Device p P x L) (mem : Stable P M)
    (data : Contains .column 3 (p.readBlock t.1) (p.coeffView x) M)
    (r : Fin 8) (hs : Abs s (before m r) (currentRegs p L t r)) :
    ∃ z, Lane P t (readSet p t) M N s z blank ∧
      Abs z (site m r).test (beginRegs p x L t r) := by
  have rd : Load (P.env t) (readSet p t) M (.sp .global) 8 (pointer p L t r).toNat
      (termAt p x t r).toNat := by
    have hi := pid8_lt t.2 r.isLt
    rw [pointer_eq p L t r]
    exact D.readScratch t (Tile.column.word_lt (p.read_lt t.1) hi) (data _ hi)
      (fun _ h => .inr ⟨_,hi,h⟩)
  have q := table_at (R := readSet p t) D mem t (p.col_table t.1) 0 (by decide)
    (fun _ => Or.inl)
  have proof := And.intro rd <| optional (r.val = 0) q <|
    keepValues [bit ((mag (termAt p x t r)).toNat < (p.q (p.col t.1)).toNat),
      mag (termAt p x t r),termAt p x t r,p.q (p.col t.1)] <|
    And.intro (congrArg some (locate t r)) <|
    keepValues [Column.row t.2 r] <|
    And.intro (congrArg some (assembled t r)) <|
    keepValues [Column.lo t.2,bias p t] <| expect (older p L t r)
  let n := (site m r).test - before m r
  have eq : before m r + n = (site m r).test := by cases m <;> fin_cases r <;> rfl
  rw [← eq]
  refine straight hs (D.codeEq t) (D.window t) n (values p x t r)
    (beginRegs p x L t r) ?_ ?_
  · cases m <;> fin_cases r <;> rfl
  · cases m <;> fin_cases r <;> ptx_trace proof

end Lift

end SigabaNeo.Lattices.GPU.Switching
