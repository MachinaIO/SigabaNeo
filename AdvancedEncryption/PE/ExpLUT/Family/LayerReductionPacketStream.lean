import PE.ExpLUT.Family.LayerReductionPacketLayout

namespace AdvancedEncryption.ExpLUT.LayerFamily.ReductionSetup
open SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices SigabaNeo.Tape SigabaNeo.Tape.MVM
  PE.TapeBanks PE.BranchingProgram AdvancedEncryption.ExpLUT.Prog
set_option backward.isDefEq.respectTransparency false

namespace PacketStream

private abbrev saved (attr query : List Bool) (tmp : Store 3) := banks (![attr,query] : Store 2) tmp
private abbrev leftState (raw acc : List Bool) := banks (![raw,acc,[]] : Store 3) (PublicEntry.store raw [])
abbrev state (raw attr query acc : List Bool) : Store (358+5) :=
  banks (leftState raw acc) (saved attr query (fun _ => []))

private noncomputable def loadWalk (D : Dims) (S i : ℕ) (byte : Bool) :=
  (Tape.Prog.cp (Fin.natAdd 2 (1 : Fin 3)) (Fin.castAdd 3 (0 : Fin 2))).seq <|
    (Tape.Prog.cp (Fin.natAdd 2 (2 : Fin 3)) (Fin.castAdd 3 (1 : Fin 2))).seq
      (second 2 (StateWalk.monomial D S i byte))

private theorem loadWalk_run (D : Dims) (S i : ℕ) (byte : Bool) (attr query : List Bool) :
    (loadWalk D S i byte).run (saved attr query (fun _ => [])) =
      saved attr query ((StateWalk.monomial D S i byte).run ![[],attr,query]) := by
  rw [loadWalk,Tape.Prog.run_seq,copy_to_second,Tape.Prog.run_seq,copy_to_second,second_run]
  congr 2
  funext j; fin_cases j <;> rfl

private abbrev accTape := Fin.castAdd 355 (1 : Fin 3)
private abbrev resultTape := Fin.natAdd 2 (0 : Fin 3)
private def clearWalk := second 2 (setTapes (fun _ : Fin 3 => []) (List.finRange 3))

private noncomputable def appendPower (D : Dims) (S i : ℕ) (byte : Bool) :=
  (second 358 (loadWalk D S i byte)).seq <|
    (Tape.Prog.appendP (Fin.castAdd 5 accTape) (Fin.natAdd 358 resultTape) (D.N*D.K)).seq (second 358 clearWalk)

private theorem appendPower_run (D : Dims) {S t : ℕ} (hS : 0 < S) (F : Growing.Program S (t+1))
    (x : Growing.Attribute (t+1)) (i : Fin (t+1)) (byte : Bool) (raw acc : List Bool) :
    let attr := Growing.encAttribute (t+1) x
    let query := matrixTableWord hS F
    let z := (GrowingBP.program hS F).state (fun j => (x j).val) i
    let out := (rEnc D).enc ((setting D).E.X^(z + if byte then S*(x i).val else 0))
    (appendPower D S i byte).run (state raw attr query acc) = state raw attr query (acc++out) := by
  intro attr query z out
  let tmp := (StateWalk.monomial D S i byte).run ![[],attr,query]
  have result : saved attr query tmp resultTape = out := StateWalk.monomial_run D hS F x i byte
  have drain := appendAcross accTape resultTape (leftState raw acc) (saved attr query tmp)
  rw [result,(rEnc D).length] at drain
  rw [appendPower,Tape.Prog.run_seq,second_run,loadWalk_run,Tape.Prog.run_seq,drain,second_run]
  have l : Function.update (leftState raw acc) accTape (leftState raw acc accTape ++ out) =
      leftState raw (acc++out) := by
    funext j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · fin_cases a <;> rfl
    · have ne : Fin.natAdd 3 b ≠ accTape := by
        intro e; have h := congrArg Fin.val e; change 3+b.val = 1 at h; omega
      rw [Function.update_of_ne ne]
      simp [banks,Fin.addCases_right]
  have r : Function.update (saved attr query tmp) resultTape [] =
      saved attr query (Function.update tmp 0 []) := by
    funext j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · fin_cases a <;> rfl
    · fin_cases b <;> rfl
  rw [l,r,clearWalk,second_run,setTapes_run]
  congr 3
  funext j; simp

noncomputable def emit (D : Dims) (S t : ℕ) (r : Rest (Wb D) (Jh D) D.K) :
    PacketPart D (t+1) → Tape.Prog (358+5)
  | .power i byte => appendPower D S i byte
  | .binary p => first 5 (first 355 (PacketBit.writeList (p.entries r)))
  | .matrix p a c => first 5 (appendResults (D.N*D.K) (PublicEntry.program S a c) [p])

set_option maxRecDepth 12000 in
theorem emit_run (S t : ℕ) (hS : 0 < S) (F : Growing.Program S (t+1))
    (s : Raw (dimensions (address S) (t+1)) (t+1)) (r : Rest (Wb (dimensions (address S) (t+1)))
      (Jh (dimensions (address S) (t+1))) (dimensions (address S) (t+1)).K)
    (p : PacketPart (dimensions (address S) (t+1)) (t+1)) (acc : List Bool) :
    let D := dimensions (address S) (t+1)
    let v := PublicEntry.sampledView S t s
    let raw := (wordEnc D (t+1)).enc s
    let attr := Growing.encAttribute (t+1) s.1
    let query := matrixTableWord hS F
    (emit D S t r p).run (state raw attr query acc) = state raw attr query
      (acc++encL D.N D.K (p.words hS F s v.1 v.2 r)) := by
  intro D v raw attr query
  cases p with
  | power i byte => simpa only [emit,PacketPart.words,encL,List.flatMap_cons,List.flatMap_nil,List.append_nil,rEnc_enc]
      using appendPower_run D hS F s.1 i byte raw acc
  | binary p => rw [emit,first_run,first_run,PrivateRows.run]; rfl
  | matrix p a c =>
    let w := fun e => (rEnc D).enc (PublicEntry.value v.1 v.2 a c e)
    have h := appendResults_run (D.N*D.K) (PublicEntry.program S a c) w raw
      (fun _ => (rEnc D).length _) (PublicEntry.program_run S t s a c) [p] acc
    rw [emit,first_run,h]
    simp [w,PacketPart.words,encL,rEnc_enc]

noncomputable def build (D : Dims) (S t : ℕ) : List (Rest (Wb D) (Jh D) D.K × PacketPart D (t+1)) →
    Tape.Prog (358+5)
  | [] => .prim (.copy 0 0)
  | (r,p)::xs => (emit D S t r p).seq (build D S t xs)

noncomputable def packets (D : Dims) (S t : ℕ) :=
  build D S t ((seRestL D).flatMap fun r => (PacketPart.layout D t).map (Prod.mk r))

theorem emit_ok (D : Dims) (S t : ℕ) (r : Rest (Wb D) (Jh D) D.K) (p : PacketPart D (t+1)) :
    Deterministic (emit D S t r p) := by
  cases p with
  | binary p => exact ((PacketBit.writeList_ok (p.entries r)).left 355).left 5
  | matrix p a c => exact (appendResults_cert _ _ (PublicEntry.program_ok S a c) _).left _
  | power i byte =>
    have walk := StateWalk.monomial_ok D S i byte
    have load : Deterministic (loadWalk D S i byte) :=
      (Deterministic.prim _).seq ((Deterministic.prim _).seq (walk.right 2))
    have clear : Deterministic clearWalk := Deterministic.right _ ⟨setTapes_wf ..,setTapes_det ..⟩
    exact (load.right _).seq (Deterministic.seq ⟨Tape.Prog.wf_appendP ..,Tape.Prog.coinFree_appendP ..⟩ (clear.right _))

theorem packets_ok (D : Dims) (S t : ℕ) : Deterministic (packets D S t) := by
  have go (xs) : Deterministic (build D S t xs) := by
    induction xs with
    | nil => exact Deterministic.prim _
    | cons rp xs ih => exact (emit_ok D S t rp.1 rp.2).seq ih
  exact go _

theorem packets_run (S t : ℕ) (hS : 0 < S) (F : Growing.Program S (t+1))
    (s : Raw (dimensions (address S) (t+1)) (t+1)) (acc : List Bool) :
    let D := dimensions (address S) (t+1)
    let v := PublicEntry.sampledView S t s
    let raw := (wordEnc D (t+1)).enc s
    let attr := Growing.encAttribute (t+1) s.1
    let query := matrixTableWord hS F
    (packets D S t).run (state raw attr query acc) = state raw attr query (acc++encL D.N D.K
      ((seRestL D).flatMap (sePkOf D hS F v.1 v.2 (fun j => (s.1 j).val) (AdvancedEncryption.ExpLUT.progOf s.2.2.2.2.2.2)))) := by
  intro D v raw attr query
  have go (xs) (a : List Bool) : (build D S t xs).run (state raw attr query a) = state raw attr query
      (a++encL D.N D.K (xs.flatMap fun rp => rp.2.words hS F s v.1 v.2 rp.1)) := by
    induction xs generalizing a with
    | nil => simp [build,Tape.Prog.run_copy,encL]
    | cons rp xs ih =>
      rcases rp with ⟨r,p⟩
      rw [build,Tape.Prog.run_seq,emit_run S t hS F s r p a,ih]
      simp [encL,List.append_assoc,v,D]
  rw [packets,go]
  simp only [List.flatMap_assoc,List.flatMap_map,PacketPart.layout_words]
  rfl

end PacketStream
end AdvancedEncryption.ExpLUT.LayerFamily.ReductionSetup
