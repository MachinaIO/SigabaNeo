import PE.ExpLUT.Family.LayerReductionPacketKey
import PE.ExpLUT.Family.LayerReductionFields

namespace AdvancedEncryption.ExpLUT.LayerFamily.ReductionSetup

open SigabaNeo.Tape.MVM SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices SigabaNeo.Tape AdvancedEncryption.ExpLUT.Prog Cslib
set_option backward.isDefEq.respectTransparency false

/-- A binary ring entry of a slab is either structural or a bit of a programmed column. -/
inductive PacketBit (D : Dims) (n : ℕ) where
  | literal (b : Bool)
  | column (i : PrI (setting D) (Fin n)) (w : Wb D)

namespace PacketBit
variable {D : Dims} {n : ℕ}

def value (s : Raw D n) : PacketBit D n → Bool
  | .literal b => b
  | .column i w => s.2.2.2.2.2.2 i w

private noncomputable def field (i : PrI (setting D) (Fin n)) (w : Wb D) :
    Field (wordEnc D n) Prog.bitEnc (fun s => s.2.2.2.2.2.2 i w) :=
  (columnField D n i).comp (Field.entry _ w)

private noncomputable def emit (D : Dims) (b : Bool) : Tape.Prog 3 :=
  .seq (Tape.Prog.putW 2 ((rEnc D).enc (bitVal b))) <|
  .seq (Tape.Prog.appendP 1 2 (D.N*D.K)) (.prim (.clear 2))

private theorem emit_run (D : Dims) (b : Bool) (src acc tmp : List Bool) :
    (emit D b).run ![src,acc,tmp] = ![src,acc++(rEnc D).enc (bitVal b),[]] := by
  rw [emit,Tape.Prog.run_seq,Tape.Prog.run_putW,Tape.Prog.run_seq,Tape.Prog.run_appendP (by decide),Tape.Prog.run_clear]
  funext i
  fin_cases i <;> simp [←(rEnc D).length (bitVal b)]

noncomputable def write : PacketBit D n → Tape.Prog 3
  | .literal b => emit D b
  | .column i w =>
    .seq (.prim (.copy 2 0)) <| .seq (Tape.Prog.tailsP 2 (field i w).offset)
      (.ifBit 2 (emit D true) (emit D false))

theorem write_run (a : PacketBit D n) (s : Raw D n) (acc : List Bool) :
    a.write.run ![(wordEnc D n).enc s,acc,[]] =
      ![(wordEnc D n).enc s,acc++(rEnc D).enc (bitVal (a.value s)),[]] := by
  cases a with
  | literal b => exact emit_run ..
  | column i w =>
    obtain ⟨l,r,hl,eq⟩ := (field i w).split s
    let raw := (wordEnc D n).enc s
    have read : raw.drop (field i w).offset = s.2.2.2.2.2.2 i w :: r := by
      rw [←hl,show raw = _ from eq,List.append_assoc,List.drop_append_length]
      rfl
    rw [write,Tape.Prog.run_seq,Tape.Prog.run_copy,Tape.Prog.run_seq,Tape.Prog.run_tailsP]
    change ((Tape.Prog.ifBit 2 (emit D true) (emit D false)).run
      (Function.update (Function.update ![raw,acc,[]] 2 raw) 2 (raw.drop (field i w).offset))) = _
    rw [read]
    have store : Function.update (Function.update ![raw,acc,[]] 2 raw) 2 (s.2.2.2.2.2.2 i w :: r) =
        ![raw,acc,s.2.2.2.2.2.2 i w :: r] := by funext j; fin_cases j <;> simp
    rw [store,Tape.Prog.run_ifBit]
    cases h : s.2.2.2.2.2.2 i w <;> simp [value,h,emit_run,raw]

noncomputable def writeList : List (PacketBit D n) → Tape.Prog 3
  | [] => .prim (.copy 0 0)
  | a::as => .seq a.write (writeList as)

private theorem emit_ok (D : Dims) (b : Bool) : Deterministic (emit D b) :=
  Deterministic.seq ⟨Tape.Prog.wf_putW ..,Tape.Prog.coinFree_putW ..⟩
    (Deterministic.seq ⟨Tape.Prog.wf_appendP ..,Tape.Prog.coinFree_appendP ..⟩ (Deterministic.prim _))

theorem write_ok (a : PacketBit D n) : Deterministic a.write := by
  cases a with
  | literal b => exact emit_ok D b
  | column i w =>
    apply (Deterministic.prim _).seq
    apply Deterministic.seq ⟨Tape.Prog.wf_tailsP ..,Tape.Prog.coinFree_tailsP ..⟩
    exact ⟨⟨(emit_ok D true).1,(emit_ok D false).1⟩,
      Bool.and_eq_true_iff.mpr ⟨(emit_ok D true).2,(emit_ok D false).2⟩⟩

theorem writeList_ok (as : List (PacketBit D n)) : Deterministic (writeList as) := by
  induction as with
  | nil => exact Deterministic.prim _
  | cons a as ih => exact (write_ok a).seq ih

theorem writeList_run (as : List (PacketBit D n)) (s : Raw D n) (acc : List Bool) :
    (writeList as).run ![(wordEnc D n).enc s,acc,[]] =
    ![(wordEnc D n).enc s,acc++encL D.N D.K (as.map (fun a => bitVal (a.value s))),[]] := by
  induction as generalizing acc with
  | nil => simp [writeList,Tape.Prog.run_copy,encL]
  | cons a as ih => rw [writeList,Tape.Prog.run_seq,write_run,ih]; simp [encL,rEnc_enc,List.append_assoc]

end PacketBit
end AdvancedEncryption.ExpLUT.LayerFamily.ReductionSetup
