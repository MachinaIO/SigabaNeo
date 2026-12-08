import PE.ExpLUT.Family.LayerReductionStateWalk

namespace AdvancedEncryption.ExpLUT.LayerFamily.ReductionSetup
open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.MVM SigabaNeo.Lattices
  PE.BranchingProgram AdvancedEncryption.ExpLUT.Prog

/-- The slab stream interleaves matrix entries, programmed rows and two query-dependent powers. -/
inductive PacketPart (D : Dims) (n : ℕ) where
  | matrix (p : PublicEntry D n) (a : Fin 2) (c : Col D.K)
  | binary (p : PrivateRows D n)
  | power (j : Fin n) (includeByte : Bool)

namespace PacketPart
variable {D : Dims} {t : ℕ}
private def matrixEntries (p : PublicEntry D (t+1)) : List (PacketPart D (t+1)) :=
  (Enum.list (α := Fin 2)).flatMap fun a => Enum.list.map (matrix p a)
private def digitEntries (p : Dig D.K → PublicEntry D (t+1)) :=
  Enum.list.flatMap fun d => matrixEntries (p d)

def layout (D : Dims) (t : ℕ) : List (PacketPart D (t+1)) :=
  (List.range D.b).flatMap (fun k => if h : k < D.b then
    let j : Fin D.b := ⟨k,h⟩
    matrixEntries (.gadget j) ++ [.binary (.autoDigits j),.binary (.inverse j)] ++
      digitEntries (.auto j) ++ [.binary (.forward j)] ++ matrixEntries (.helper j)
    else []) ++ [.binary .initial] ++ matrixEntries .initial ++
  (List.range (t+1)).flatMap (fun i => if h : i < t+1 then
    let j : Fin (t+1) := ⟨i,h⟩
    digitEntries (.input j) ++ matrixEntries (.cipher j) ++
      [.power j false,.binary (.input j),.binary (.inputDigits j),.power j true]
    else [])

noncomputable def words {S : ℕ} (hS : 0 < S) (F : Growing.Program S (t+1)) (s : Raw D (t+1))
    (pk : MPK (setting D) (Wb D) (Jh D) (Fin (t+1)))
    (ct : Ciphertext (setting D) (Wb D) (Jh D) (Fin (t+1))) (r : Rest (Wb D) (Jh D) D.K) :
    PacketPart D (t+1) → List (Rg D)
  | .matrix p a c => [p.value pk ct a c]
  | .binary p => p.words s r
  | .power i byte => [(setting D).E.X^((GrowingBP.program hS F).state (fun j => (s.1 j).val) i +
      if byte then S*(s.1 i).val else 0)]

theorem layout_words {S : ℕ} (hS : 0 < S) (F : Growing.Program S (t+1)) (s : Raw D (t+1))
    (pk : MPK (setting D) (Wb D) (Jh D) (Fin (t+1)))
    (ct : Ciphertext (setting D) (Wb D) (Jh D) (Fin (t+1))) (r : Rest (Wb D) (Jh D) D.K) :
    (layout D t).flatMap (words hS F s pk ct r) =
      sePkOf D hS F pk ct (fun j => (s.1 j).val) (AdvancedEncryption.ExpLUT.progOf s.2.2.2.2.2.2) r := by
  let w := words hS F s pk ct r
  have mat (p : PublicEntry D (t+1)) : (matrixEntries p).flatMap w =
      matL (fun a c => p.value pk ct a c) := by
    simp [matrixEntries,matL,List.flatMap_assoc,List.flatMap_map,w,words,← List.map_eq_flatMap]
  have dig (p : Dig D.K → PublicEntry D (t+1)) : (digitEntries p).flatMap w =
      adL (fun d a c => (p d).value pk ct a c) := by
    simp [digitEntries,adL,List.flatMap_assoc,mat]
  change (layout D t).flatMap w = _
  unfold layout sePkOf sePacket
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,mat,List.append_assoc,seStream,seStepsL]
  congr 1
  · rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro k hk
    have hk' := List.mem_range.mp hk
    simp only [dite_eq_left hk',List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      mat,dig,w,words,seRec,seBitsOf,PublicEntry.value,PrivateRows.words,evalPub,evalData,finExt,
      show k < (setting D).b from hk',List.append_assoc]
    rfl
  · congr 1
    congr 1
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro i hi
    have hi' := List.mem_range.mp hi
    have read : (GrowingBP.program hS F).read i = ⟨i,hi'⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi')
    simp only [dite_eq_left hi',List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      mat,dig,w,words,seStepRec,PublicEntry.value,PrivateRows.words,evalData,read,Bool.false_eq_true,
      ite_false,ite_true,Nat.add_zero,List.cons_append,List.nil_append]
    rfl

end PacketPart
end AdvancedEncryption.ExpLUT.LayerFamily.ReductionSetup
