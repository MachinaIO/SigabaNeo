import ExpLUT.DecodeMemory
import ExpLUT.ReplayGraph

/-! Bridge a serial producer history to the CRT theorem. The four rows
are read out of the stores, without supplying a separate row oracle. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

namespace Replay

def location (heap : List Alloc) (a : Nat) : Option Loc :=
  KLaunch.allocLoc { grid := (1,1,1), block := (1,1,1), dyn := 0,
                     args := [], allocs := heap } 1 a

def stored (heap : List Alloc) (m : Bytes) (a : Nat) : Option (Fin 256) := do
  let l ← location heap a
  m[l]?

/-- Read the absolute-address image after the wait. Unchanged bytes are
taken from the same initial allocations as every batch in the schedule. -/
def snapshot (heap : List Alloc) (m : Bytes) : ByteMemory := fun a =>
  stored heap m a <|> (do
    let .heap k j ← location heap a | none
    (← heap[k]?).init j)

def word (m : ByteMemory) (a : Nat) :=
  (List.range 8).foldr (fun j x => ((m (a+j)).getD 0).val + 256*x) 0

/-- The supplied PhaseInput provides addresses, public messages and moduli.
Its row field is discarded. -/
def withRows (heap : List Alloc) (m : Bytes) (n : Nat) (p : PhaseInput) : PhaseInput :=
  { p with row := fun j i => word (stored heap m) (p.res + 8*(2*n*j+i)) }

/-- Require a producer store at every row byte, including the zero auxiliary
towers. The check is independent of the initial contents of the row array. -/
def rowsReady (heap : List Alloc) (m : Bytes) (n : Nat) (p : PhaseInput) : Bool :=
  (List.range (8*n)).all fun i =>
    let v := rowImage (withRows heap m n p) n i
    (List.range 8).all fun j => stored heap m (p.res+8*i+j) == some (byteOf v j)

end Replay

theorem replay_rows {heap m n p} (ok : rowsReady heap m n p = true) :
    publishRows (snapshot heap m) (withRows heap m n p) n (List.range (8*n)) =
      snapshot heap m := by
  let q := withRows heap m n p
  have unchanged (i : Nat) (hi : i < 8*n) :
      storeWord (snapshot heap m) (q.res+8*i) (rowImage q n i) = snapshot heap m := by
    funext x
    rw [storeWord]
    split
    next h =>
      let j := x-(q.res+8*i)
      have hj : j < 8 := by unfold j; omega
      have byte := List.all_eq_true.mp (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
        j (List.mem_range.mpr hj)
      change (stored heap m (q.res+8*i+j) == some (byteOf (rowImage q n i) j)) = true at byte
      have bx := eq_of_beq byte
      have addr : q.res+8*i+j=x := by unfold j; omega
      rw [addr] at bx
      unfold snapshot
      rw [bx]
      rfl
    · rfl
  have fold (is : List Nat) (h : ∀ i ∈ is, i < 8*n) :
      publishWords (snapshot heap m) q.res (rowImage q n) is = snapshot heap m := by
    induction is with
    | nil => rfl
    | cons a is ih =>
      unfold publishWords
      rw [List.foldl_cons,unchanged a (h a (.head _))]
      exact ih (fun i hi => h i (.tail a hi))
  exact fold _ (fun i hi => List.mem_range.mp hi)

variable {heap : List Alloc} {bs : List Batch} {m : Bytes} {r : Arena} {p : PhaseInput}
  {code : Code} {inv : Nat → Nat → Nat} {v : Nat → Nat} {table : Int → Nat}

theorem replay_small_crt (ran : Replay.schedule heap bs {} = .ok m)
    (ready : rowsReady heap m 64 p = true) (t : DecodeTail)
    (h : DecodeData (withRows heap m 64 p) 4 table inv v)
    (hc : (withRows heap m 64 p).Canonical 64) (nz : ∀ k, table k % B ≠ 0)
    (hb : code = phaseHead 4 1289 36864 74752 ++ t.body 793 795 5120)
    (exit : code[1289]? = some (none,.exit))
    (hv : t.checked 793 795 (tailMarks 4) = true) (hm : Formula.matchesDecision 4 t = true)
    (fit : (withRows heap m 64 p).fits) (buf : DecodeBuffers r (withRows heap m 64 p) 64 36864 74752
        (snapshot heap m) t table) :
    let q := withRows heap m 64 p
    History heap bs {} m ∧
      DecodeBlock r (snapshot heap m) q (decodeKernel 4 code)
        (decodeTrace q 4 36864 74752 5120 t table (crtByte h)) (address p.res 5120) (crtByte h) := by
  have block := decode_small_memory t h hc nz hb exit hv hm fit buf (.refl _)
  rw [replay_rows ready] at block
  exact ⟨replay_schedule ran,block⟩

theorem replay_noisy_crt (ran : Replay.schedule heap bs {} = .ok m)
    (ready : rowsReady heap m 112 p = true) (t : DecodeTail)
    (h : DecodeData (withRows heap m 112 p) 7 table inv v)
    (hc : (withRows heap m 112 p).Canonical 112) (nz : ∀ k, table k % B ≠ 0)
    (hb : code = phaseHead 7 2652 263424 528640 ++ t.body 1373 8 8960)
    (exit : code[2652]? = some (none,.exit))
    (hv : t.checked 1373 8 (tailMarks 7) = true) (hm : Formula.matchesDecision 7 t = true)
    (fit : (withRows heap m 112 p).fits) (buf : DecodeBuffers r (withRows heap m 112 p) 112 263424 528640
        (snapshot heap m) t table) :
    let q := withRows heap m 112 p
    History heap bs {} m ∧
      DecodeBlock r (snapshot heap m) q (decodeKernel 7 code)
        (decodeTrace q 7 263424 528640 8960 t table (crtByte h)) (address p.res 8960) (crtByte h) := by
  have block := decode_noisy_memory t h hc nz hb exit hv hm fit buf (.refl _)
  rw [replay_rows ready] at block
  exact ⟨replay_schedule ran,block⟩

#print axioms replay_rows
#print axioms replay_small_crt
#print axioms replay_noisy_crt
end ExpLUT
