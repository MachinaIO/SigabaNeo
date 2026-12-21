import ExpLUT.ProgressReplay

/-! Static fuel accounting. The only back edge targets the first row load
at PC 469, or the two address instructions before the load at PC 809. -/
namespace ExpLUT
open Lachesis Lachesis.Front TailCmd
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace Checked

def credit (start stop pc : Nat) :=
  if start ≤ pc ∧ pc ≤ stop then stop-pc else 3000-pc

def decodeRank (L : Nat) := if L = 4 then credit 469 469 else credit 807 809

private theorem integerOfTotal {o : AluOp} {m args} (ok : total m args o) : integer o := by
  unfold total at ok
  split at ok <;> first | contradiction | rfl

private theorem tailRank {start stop pc ring res dest bit off m cs}
    (past : stop < pc) (room : pc + List.length cs < 3000)
    (ok : valid ring res bit m cs) :
    ((cs.map (TailCmd.emit ring) ++ ending res dest bit off).zipIdx pc).all
      (fun (ins,k) => lineOK (credit start stop) k ins) = true := by
  induction cs generalizing m pc with
  | nil =>
    have dec : credit start stop (pc+1) < credit start stop pc := by
      simp only [List.length_nil] at room
      unfold credit
      split_ifs <;> omega
    simp [ending,List.zipIdx_cons,lineOK,integer,dec]
  | cons c cs ih =>
    have dec : credit start stop (pc+1) < credit start stop pc := by
      unfold credit
      split_ifs <;> omega
    simp only [valid,Bool.and_eq_true] at ok
    simp only [List.length_cons] at room
    rw [List.map_cons,List.cons_append,List.zipIdx_cons,List.all_cons, Bool.and_eq_true]
    refine ⟨?_,ih (pc := pc+1) (by omega) (by omega) ok.2⟩
    have safeC := ok.1.2
    cases c with
    | load => rfl
    | alu =>
      simp only [safe,Bool.and_eq_true] at safeC
      simp [TailCmd.emit,lineOK,dec,integerOfTotal safeC.2]

private theorem loadCount (cs : List TailCmd) (r : Nat) (table : Int → Nat) :
    (cs.flatMap (TailCmd.access r table)).length ≤ cs.length := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    cases c <;> simp only [TailCmd.access,List.length_cons,List.length_nil] <;> omega

/-- A uniform upper bound for every lane, counting the exit. -/
def DecodeBudget (L : Nat) (code : Code) (tr : List Access) :=
  ranked (decodeRank L) code ∧ (tr.length+1)*3001 ≤ 12000000

end Checked
open Checked

theorem decode_rank_bounded (L i : Nat) : decodeRank L i < 3001 := by
  unfold decodeRank
  split <;> simp only [credit] <;> split_ifs <;> omega

#print axioms decode_rank_bounded

theorem decode_small_budget {code : Code} {t : DecodeTail}
    (body : code = phaseHead 4 1289 36864 74752 ++ t.body 793 795 5120)
    (size : code.length = 1291) (ok : t.checked 793 795 (tailMarks 4))
    (p : PhaseInput) (table : Int → Nat) (bit : Nat) :
    DecodeBudget 4 code (decodeTrace p 4 36864 74752 5120 t table bit) := by
  have n : (phaseHead 4 1289 36864 74752).length = 990 := by decide +kernel
  have members : t.commands.length = 297 := by
    simp only [body,List.length_append,n,DecodeTail.body,List.length_map,ending,
      List.length_cons,List.length_nil] at size
    omega
  constructor
  · have head : ranked (decodeRank 4) (phaseHead 4 1289 36864 74752) := by decide +kernel
    rw [body,ranked,List.zipIdx_append,List.all_append,Bool.and_eq_true]
    refine ⟨head,?_⟩
    rw [Nat.zero_add,n]
    simp only [DecodeTail.checked,Bool.and_eq_true] at ok
    exact tailRank (start := 469) (stop := 469) (pc := 990) (by decide)
      (by omega) ok.2
  · have front : (phaseTrace p 4 36864 74752).length = 523 := by rfl
    have tail := loadCount t.commands p.ring table
    simp only [decodeTrace,List.length_append,List.length_cons,List.length_nil]
    omega

#print axioms decode_small_budget

theorem decode_noisy_budget {code : Code} {t : DecodeTail}
    (body : code = phaseHead 7 2652 263424 528640 ++ t.body 1373 8 8960)
    (size : code.length = 2654) (ok : t.checked 1373 8 (tailMarks 7))
    (p : PhaseInput) (table : Int → Nat) (bit : Nat) :
    DecodeBudget 7 code (decodeTrace p 7 263424 528640 8960 t table bit) := by
  have n : (phaseHead 7 2652 263424 528640).length = 1711 := by decide +kernel
  have members : t.commands.length = 939 := by
    simp only [body,List.length_append,n,DecodeTail.body,List.length_map,ending,
      List.length_cons,List.length_nil] at size
    omega
  constructor
  · have head : ranked (decodeRank 7) (phaseHead 7 2652 263424 528640) := by decide +kernel
    rw [body,ranked,List.zipIdx_append,List.all_append,Bool.and_eq_true]
    refine ⟨head,?_⟩
    rw [Nat.zero_add,n]
    simp only [DecodeTail.checked,Bool.and_eq_true] at ok
    exact tailRank (start := 807) (stop := 809) (pc := 1711) (by decide)
      (by omega) ok.2
  · have front : (phaseTrace p 7 263424 528640).length = 909 := by rfl
    have tail := loadCount t.commands p.ring table
    simp only [decodeTrace,List.length_append,List.length_cons,List.length_nil]
    omega

#print axioms decode_noisy_budget

end ExpLUT
