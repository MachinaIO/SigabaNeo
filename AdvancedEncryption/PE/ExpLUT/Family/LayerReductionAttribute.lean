import PE.ExpLUT.Family.LayerReductionMatrix
import PE.Utils.BranchingProgram.Byte

namespace AdvancedEncryption.ExpLUT.LayerFamily.ReductionSetup
open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape PE.TapeBanks PE.BranchingProgram AdvancedEncryption.ExpLUT.Prog

private def byteCodec : FixedEnc (Symbol w8) 8 :=
  ⟨symbolBits w8,symbolBits_injective w8,length_symbolBits w8⟩

private noncomputable def attributeField (D : Dims) (n : ℕ) (j : Fin n) :
    Field (wordEnc D n) byteCodec (fun s => s.1 j) := by
  let f := Field.entry byteCodec j
  let one : Field (attributeEnc n) byteCodec (fun (x : Growing.Attribute n) => x j) :=
    ⟨f.offset,fun x => by
      obtain ⟨left,right,h,eq⟩ := f.split x
      refine ⟨left,right,h,?_⟩
      change (List.ofFn x).flatMap (symbolBits w8) = _
      rw [List.ofFn_eq_map,List.flatMap_map]
      simpa only [FixedEnc.fun,FixedEnc.encList,List.flatMap_map,byteCodec,Enum.list] using eq⟩
  exact (Field.first _ _).comp one

private def advance : Tape.Prog 3 := .prim (.tail 1)

private theorem advance_run (raw bits : List Bool) (b : Bool) :
    advance.run ![raw,b::bits,[]] = ![raw,bits,[]] := by
  rw [advance,Tape.Prog.run_tail]
  funext i; fin_cases i <;> rfl

/-- Read one byte most significant bit first, selecting a fixed continuation. -/
private def selectByte (emit : ℕ → Tape.Prog (3+247)) : ℕ → ℕ → Tape.Prog (3+247)
  | 0, acc => emit acc
  | k+1, acc => .ifBit (Fin.castAdd 247 (1 : Fin 3))
    ((first 247 advance).seq (selectByte emit k (2*acc+1)))
    ((first 247 advance).seq (selectByte emit k (2*acc)))

private theorem select_run (emit : ℕ → Tape.Prog (3+247)) (raw : List Bool) (old : Store 247) :
    ∀ (bs : List Bool) (acc : ℕ), (selectByte emit bs.length acc).run (banks ![raw,bs,[]] old) =
      (emit (bs.foldl (fun a b => 2*a+b.toNat) acc)).run (banks ![raw,[],[]] old)
  | [],_ => rfl
  | b::bs,acc => by
    cases b <;> simp only [List.length_cons,selectByte,Tape.Prog.run_ifBit,List.foldl_cons]
    all_goals change ((first 247 advance).seq _).run _ = _
    all_goals rw [Tape.Prog.run_seq,first_run,advance_run]
    all_goals exact select_run emit raw old bs _

private noncomputable def selectAttribute (D : Dims) (n : ℕ) (j : Fin n)
    (emit : ℕ → Tape.Prog (3+247)) :=
  (first 247 (Field.append (attributeField D n j).offset 8)).seq (selectByte emit 8 0)

private theorem selectAttribute_run (D : Dims) (n : ℕ) (j : Fin n)
    (emit : ℕ → Tape.Prog (3+247)) (s : Raw D n) (old : Store 247) :
    let raw := (wordEnc D n).enc s
    (selectAttribute D n j emit).run (banks ![raw,[],[]] old) =
      (emit (s.1 j).val).run (banks ![raw,[],[]] old) := by
  intro raw
  let bits := symbolBits w8 (s.1 j)
  have byte := Field.append_run (attributeField D n j) s []
  change (Field.append _ 8).run ![raw,[],[]] = ![raw,[]++bits,[]] at byte
  rw [List.nil_append] at byte
  have select := select_run emit raw old bits 0
  rw [show bits.length = 8 from length_symbolBits w8 _] at select
  have read : bits.foldl (fun a b => 2*a+b.toNat) 0 = (s.1 j).val := ofBits_symBits _
  rw [selectAttribute,Tape.Prog.run_seq,first_run,byte,select,read]

noncomputable def attributeEntry (D : Dims) (n w : ℕ) (j : Fin n) (c : Col D.K) :
    Tape.Prog (3+247) :=
  selectAttribute D n j (fun x => (hashBlock D n 0 (.inl (j,c))).seq
      (addConstant D ((setting D).E.X^(w*x)*(setting D).G 0 c)))

set_option maxRecDepth 6500 in
theorem attributeEntry_run (S t : ℕ) (s : Raw (dimensions (address S) (t+1)) (t+1))
    (j : Fin (t+1)) (c : Col (dimensions (address S) (t+1)).K) (old : Store 247) :
    let d := dimensions (address S) (t+1)
    let raw := (wordEnc d (t+1)).enc s
    (attributeEntry d (t+1) S j c).run (banks ![raw,[],[]] old) =
      banks ![raw,(rEnc d).enc ((programmedKey S t s).a j c),[]] (fun _ => []) := by
  intro d raw
  let idx : PrI (setting d) (Fin (t+1)) := .inl (j,c)
  let v : Rg d := hpOf (publicData d (t+1) s).Bb s.2.2.2.2.2.2 idx 0
  let shift (x : ℕ) := (setting d).E.X^(S*x)*(setting d).G 0 c
  let emit (x : ℕ) := (hashBlock d (t+1) 0 idx).seq (addConstant d (shift x))
  change (selectAttribute d (t+1) j emit).run _ = _
  rw [selectAttribute_run]
  have h := hashBlock_run d (t+1) 0 idx s old
  change (hashBlock d (t+1) 0 idx).run (banks ![raw,[],[]] old) =
    banks ![raw,(rEnc d).enc v,[]] (fun _ => []) at h
  have val : (programmedKey S t s).a j c = v+shift (s.1 j).val := by
    simp only [programmedKey,toSecret,view2,progMPK,progA,publicData,v,idx,shift,d]
  rw [val]
  exact (congrArg (addConstant d (shift (s.1 j).val)).run h).trans
    (addConstant_run d (shift (s.1 j).val) v raw _)

/-- Append the complete position-dependent field a in the key codec's order. -/
noncomputable def attributeMatrix (D : Dims) (n w : ℕ) :=
  collect (D.N*D.K) (fun j : Fin n × Col D.K => attributeEntry D n w j.1 j.2) Enum.list

theorem attributeMatrix_run (S t : ℕ) (s : Raw (dimensions (address S) (t+1)) (t+1)) (acc : List Bool) :
    let D := dimensions (address S) (t+1)
    let raw := (wordEnc D (t+1)).enc s
    (attributeMatrix D (t+1) S).run (state raw acc []) =
      state raw (acc ++ (FixedEnc.fun (α := Fin (t+1)) (vecE D (Col D.K))).enc (programmedKey S t s).a) [] := by
  intro D raw
  let word (j : Fin (t+1) × Col D.K) := (rEnc D).enc ((programmedKey S t s).a j.1 j.2)
  have h := collect_run (D.N*D.K) (fun j : Fin (t+1) × Col D.K => attributeEntry D (t+1) S j.1 j.2)
    word raw (fun _ => (rEnc D).length _) (fun j => attributeEntry_run S t s j.1 j.2 _) Enum.list acc
  apply h.trans
  simp [word,vecE,Enum.list,FixedEnc.fun,FixedEnc.encList,List.product,List.flatMap_assoc,List.flatMap_map]

/-- The sampled second public row cancels the corresponding component of the
core ciphertext. The remaining dot product uses the circular-instance values. -/
private theorem bottom_eq (D : Dims) (n w : ℕ) (s : Raw D n) (j : Fin n) (c : Col D.K) :
    let P := publicData D n s
    let core := redCore s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1
    let z := s.2.2.2.2.2.2
    let fl := s.2.2.2.2.2.1
    cb2 w P (fun i => (s.1 i).val) z core fl j c =
      (fl.2.1 j c - ∑ k, sourceRow D n s .instanceValues k * SigabaNeo.Lattices.bitVal (z (.inl (j,c)) k)) +
        (setting D).E.X^(w*(s.1 j).val)*(setting D).G 1 c := by
  intro P core z fl
  change (∑ k, (s.2.2.1 (.inl k) - (s.2.1.vB (.inl k)+s.2.2.1 (.inl k))) *
    SigabaNeo.Lattices.bitVal (z (.inl (j,c)) k)) + fl.2.1 j c + _ = _
  have cancel (a b : Rg D) : b-(a+b) = -a := by abel
  simp only [cancel,neg_mul,Finset.sum_neg_distrib,sourceRow]
  abel

/-- The encrypted bottom row for a layer uses its own byte, shared hashing
code, and the independently sampled flooding word in the stored secret. -/
noncomputable def bottomEntry (D : Dims) (n w : ℕ) (j : Fin n) (c : Col D.K) :=
  selectAttribute D n j (fun x => (hashSource D n .instanceValues (.inl (j,c))).seq
    ((fieldMinus D n (bottomFlood D n j c)).seq
      (addConstant D ((setting D).E.X^(w*x)*(setting D).G 1 c))))

private theorem bottomEntry_eval (d : Dims) (n w : ℕ) (s : Raw d n)
    (j : Fin n) (c : Col d.K) (old : Store 247) :
    let raw := (wordEnc d n).enc s
    let fl := s.2.2.2.2.2.1.2.1 j c
    let v : Rg d := ∑ k, sourceRow d n s .instanceValues k * SigabaNeo.Lattices.bitVal (s.2.2.2.2.2.2 (.inl (j,c)) k)
    let g := (setting d).E.X^(w*(s.1 j).val)*(setting d).G 1 c
    (bottomEntry d n w j c).run (banks ![raw,[],[]] old) =
      banks ![raw,(rEnc d).enc (fl-v+g),[]] (fun _ => []) := by
  intro raw fl v g
  rw [bottomEntry,selectAttribute_run,Tape.Prog.run_seq,hashSource_run,Tape.Prog.run_seq]
  have minus := fieldMinus_run d n (bottomFlood d n j c) s v (fun _ => [])
  have add := addConstant_run d g (fl-v) raw (fun _ => [])
  exact (congrArg (addConstant d g).run minus).trans add

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem bottomEntry_run (S t : ℕ) (s : Raw (dimensions (address S) (t+1)) (t+1))
    (j : Fin (t+1)) (c : Col (dimensions (address S) (t+1)).K) (old : Store 247) :
    let d := dimensions (address S) (t+1)
    let sec := toSecret S t s
    let ct := (view2 (helperMap d) S sec.publicData (fun i => (sec.attributeValue i).val)
      sec.programming sec.core sec.flood).2
    let raw := (wordEnc d (t+1)).enc s
    (bottomEntry d (t+1) S j c).run (banks ![raw,[],[]] old) =
      banks ![raw,(rEnc d).enc (ct.cinBot j c),[]] (fun _ => []) := by
  intro d sec ct raw
  have val := bottom_eq d (t+1) S s j c
  dsimp only [ct,sec,toSecret,view2,ct2]
  dsimp only [publicData] at val
  rw [val]
  exact bottomEntry_eval d (t+1) S s j c old

private theorem select_cert (emit : ℕ → Tape.Prog 250) (h : ∀ x, Deterministic (emit x)) (k acc : ℕ) :
    Deterministic (selectByte emit k acc) := by
  induction k generalizing acc with
  | zero => exact h _
  | succ k ih =>
    have step (x : ℕ) := (Deterministic.left 247 (Deterministic.prim (Tape.Prim.tail (1 : Fin 3)))).seq (ih x)
    exact ⟨⟨(step _).1,(step _).1⟩,Bool.and_eq_true_iff.mpr ⟨(step _).2,(step _).2⟩⟩

private theorem selectAttribute_cert (D : Dims) (n : ℕ) (j : Fin n) (emit : ℕ → Tape.Prog 250)
    (h : ∀ x, Deterministic (emit x)) : Deterministic (selectAttribute D n j emit) :=
  (Deterministic.left _ (field_cert ..)).seq (select_cert emit h 8 0)

theorem attributeEntry_cert (D : Dims) (n w : ℕ) (j : Fin n) (c : Col D.K) :
    Deterministic (attributeEntry D n w j c) :=
  selectAttribute_cert _ _ _ _ fun _ => (hashSource_cert ..).seq (addConstant_cert ..)

theorem bottomEntry_cert (D : Dims) (n w : ℕ) (j : Fin n) (c : Col D.K) :
    Deterministic (bottomEntry D n w j c) :=
  selectAttribute_cert _ _ _ _ fun _ => (hashSource_cert ..).seq ((fieldMinus_cert ..).seq (addConstant_cert ..))

end AdvancedEncryption.ExpLUT.LayerFamily.ReductionSetup
