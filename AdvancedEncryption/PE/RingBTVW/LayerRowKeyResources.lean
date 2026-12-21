import PE.RingBTVW.LayerRowMachine
import PE.RingBTVW.LayerFieldCost
import SigabaNeoStd.Machines.Prog.AdditiveSpace

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids

open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.ValVM
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo Family Fresh RingBTVW.Prog PE.TapeBanks

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
attribute [local irreducible] PolyCost IndexedCost

private abbrev m (S t : ℕ) := parameterIndex S (t+1)
private abbrev RowsAt (S t : ℕ) := Fin (columns (m S t))
private abbrev N (S t : ℕ) := degree (m S t)
private abbrev K (S t : ℕ) := modulusBits (m S t)
private abbrev D (S t : ℕ) := digits (m S t)
private abbrev W (S t : ℕ) := lenA (N S t) (K S t) (D S t) 1

private theorem straight_family {ι : ℕ → Type} {p : ℕ → Tape.Prog j} {a : ℕ}
    (free : ∀ t, (p t).LoopFree) (count : PolyCost (fun t => (p t).pcount) a) :
    IndexedCost (fun t (_ : ι t) => p t) :=
  IndexedCost.straight count (fun t _ => free t) (fun _ _ => le_rfl)

private theorem tails_cost {ι : ℕ → Type} (i : Fin j) {f : ℕ → ℕ} {a} (hf : PolyCost f a) :
    IndexedCost (fun t (_ : ι t) => tailsP i (f t)) :=
  straight_family (fun _ => (BggLoaderCost.tails_count ..).1)
    (by simpa only [(BggLoaderCost.tails_count ..).2] using hf.add (PolyCost.const 1))

private theorem append_cost {ι : ℕ → Type} (o i : Fin j) {f : ℕ → ℕ} {a} (hf : PolyCost f a) :
    IndexedCost (fun t (_ : ι t) => appendP o i (f t)) :=
  straight_family (fun _ => loopFree_appendP ..)
    (by simpa only [pcount_appendP] using ((PolyCost.const 2).mul hf).add (PolyCost.const 1))

private theorem width_degree (S : ℕ) : PolyCost (W S) 8 :=
  ((PolyCost.const 1).mul ((PolyCost.const 2).mul (digits_upper S).succIndex)).mul
    ((ring_upper S).succIndex.mul (width_upper S).succIndex)

private theorem tails_offset (S : ℕ) :
    PolyCost (fun t => arrayOffset (N S t) (K S t) (D S t) (columns (m S t))) 12 := by
  have eq (N K k d : ℕ) : arrayOffset N K k d = d*(N*K)+(1+(2*k+2*k))*(N*K) := by
    change (Enum.list (α := Fin 1)).length * ((Enum.list (α := Fin d)).length * _) +
      (Enum.list (α := Fin 1)).length * ((Enum.list (α := TrapCol k)).length * _) = _
    simp only [RingBTVW.Algo.len_fin,RingBTVW.Prog.len_trap,one_mul]
  simp only [eq]
  have ring := (ring_upper S).succIndex.mul (width_upper S).succIndex
  have two := (PolyCost.const 2).mul (digits_upper S).succIndex
  exact ((columns_upper S).succIndex.mul ring).add (((PolyCost.const 1).add (two.add two)).mul ring)

private theorem streams_cost (S : ℕ) (hS : 0 < S) :
    IndexedCost (fun t i => selectedRowStreams S t i) := by
  obtain ⟨P,_,hp,_,runs⟩ := selectedRowStreams_resources S hS
  exact IndexedCost.straight hp (fun t i => (runs t i).1) (fun t i => (runs t i).2.1)

private theorem bits_cost {ι : ℕ → Type} (S : ℕ) :
    IndexedCost (fun t (_ : ι t) => cipherBitsProgram (N S t) (K S t) (D S t) (t+1)) :=
  (straight_family (fun _ => setTapes_loopFree ..) (BggLoaderCost.bit_initialization_count S).succIndex).seq
    (IndexedCost.fixed _ noGrow_coefBitsP)

private theorem joint_free (N K k r count padding : ℕ) (w : List Bool) (fixed : Store 256) :
    (jointLoader N K k r count padding w fixed).LoopFree :=
  ⟨loopFree_putW ..,(zipJointRows_count ..).1,(emitBits_count ..).1,trivial,setTapes_loopFree ..⟩

theorem selected_loader_resources (S : ℕ) (hS : 0 < S) :
    IndexedCost (fun t (i : RowsAt S t) => selectedGswLoader S t i) ∧
    IndexedCost (fun t (i : RowsAt S t) => selectedBggLoader S t i) := by
  obtain ⟨⟨_,gs⟩,⟨_,bs⟩⟩ := rowLoader_counts S
  have streams := streams_cost S hS
  have attr := (PolyCost.index.succIndex.mul (PolyCost.const 8)).mul (width_degree S)
  constructor
  · unfold selectedGswLoader
    apply IndexedCost.seq (IndexedCost.fixed (cp tX2 tX0) rfl)
    apply IndexedCost.seq (tails_cost _ (field_degrees S hS).1.succIndex)
    apply IndexedCost.seq (IndexedCost.fixed (clr tX1) rfl)
    exact (streams.map _).seq (straight_family (fun _ => joint_free ..) gs.succIndex)
  · unfold selectedBggLoader
    apply IndexedCost.seq (IndexedCost.fixed (cp tX2 tX0) rfl)
    apply IndexedCost.seq (IndexedCost.fixed (clr tX1) rfl)
    apply IndexedCost.seq (streams.map _)
    apply IndexedCost.seq (IndexedCost.fixed (cp 1 tX0) rfl)
    apply IndexedCost.seq ((bits_cost S).map _)
    apply IndexedCost.seq (IndexedCost.fixed (cp tX0 tX2) rfl)
    apply IndexedCost.seq (tails_cost _ (tails_offset S))
    apply IndexedCost.seq (IndexedCost.fixed (cp tX2 0) rfl)
    exact (tails_cost _ attr).seq (straight_family (fun _ => joint_free ..) bs.succIndex)

private theorem arithmetic_cost {ι : ℕ → Type} (S : ℕ) :
    IndexedCost (fun t (_ : ι t) => trapdoorRowProgram (N S t) (K S t)) := by
  have ring := (ring_upper S).mul (width_upper S)
  have word := ((PolyCost.const 1).mul ((PolyCost.const 2).mul (digits_upper S))).mul ring
  have offset := ((PolyCost.const 2).mul (digits_upper S)).mul ring
  have count := FieldCost.install_count_degree S _ _ ((word.add word).add ring) offset
  let top := stepSpec_simTop 1 1 1 1
  let gsw := stepSpec_simGsw 1 1 1 1
  have topStep : VStep _ _ _ _ := ⟨top.noGrow,top.pre_upd,top.run_eq,top.len⟩
  have gswStep : VStep _ _ _ _ := ⟨gsw.noGrow,gsw.pre_upd,gsw.run_eq,gsw.len⟩
  have topNG := noGrow_flat_compileA cipherTopCert topStep (rloopC nandC)
  have gswNG : gswProgram.NoGrow := noGrow_flat_compileA cipherGswCert gswStep (rloopC (.gate RES IA IB))
  have gsWidth := ((PolyCost.const 2).mul ((PolyCost.const 2).mul (digits_upper S).succIndex)).mul ring.succIndex
  unfold trapdoorRowProgram addRegisterRows first second
  apply IndexedCost.seq
  · apply IndexedCost.map
    apply IndexedCost.seq
    · apply IndexedCost.map
      unfold bggProgram
      apply IndexedCost.seq (IndexedCost.fixed _ topNG)
      apply IndexedCost.map
      exact (straight_family (fun _ => setTapes_loopFree ..) count.succIndex).seq
        (IndexedCost.fixed _ noGrow_keySumP)
    · apply IndexedCost.map
      unfold shortRowProgram
      exact (IndexedCost.fixed _ gswNG).seq ((tails_cost _ gsWidth).seq
        ((IndexedCost.fixed (clr 0) rfl).seq (append_cost _ _ (width_degree S))))
  · exact (IndexedCost.fixed (cp 1 28) rfl).seq ((IndexedCost.fixed (cp 2 284) rfl).seq
      ((IndexedCost.fixed _ noGrow_addRWP).map _))

private theorem trapdoor_cost (S : ℕ) (hS : 0 < S) :
    IndexedCost (fun t i => selectedTrapdoorRow S t i) := by
  obtain ⟨gs,bg⟩ := selected_loader_resources S hS
  unfold selectedTrapdoorRow first second
  apply IndexedCost.seq _ (arithmetic_cost S)
  apply IndexedCost.map
  apply IndexedCost.seq
  · exact IndexedCost.fixed _ rfl
  apply IndexedCost.seq
  · exact IndexedCost.fixed _ rfl
  exact (bg.map _).seq (gs.map _)

private theorem row_append_cost (S : ℕ) (hS : 0 < S) :
    IndexedCost (fun t i => appendSelectedRow S t i) := by
  let limit t := K S t + 2*(D S t)*(N S t)
  have limitPoly : PolyCost limit 6 := (width_upper S).succIndex.add
    (((PolyCost.const 2).mul (digits_upper S).succIndex).mul (ring_upper S).succIndex)
  have reset := ((PolyCost.const 540).mul (limitPoly.add (PolyCost.const 1))).add (PolyCost.const 1)
  unfold appendSelectedRow first second
  apply IndexedCost.seq
  · apply IndexedCost.map
    apply IndexedCost.straight reset (fun _ _ => setTapes_loopFree ..)
    intro t _
    apply setTapes_count
    intro i
    change (cipherMachineStore (N S t) (K S t) (fun _ => []) (fun _ => []) i).length ≤ K S t + 2*(K S t+1)*N S t
    simpa only [DecLayout.initial,decryptionStore,banks,Fin.addCases_right] using
      DecLayout.initial_width (N S t) (K S t) (Fin.natAdd 256 i)
  apply IndexedCost.seq
  · exact IndexedCost.fixed _ rfl
  apply IndexedCost.seq
  · exact IndexedCost.fixed _ rfl
  apply IndexedCost.seq ((trapdoor_cost S hS).map _)
  apply IndexedCost.seq
  · exact IndexedCost.fixed _ rfl
  exact (append_cost _ _ (width_degree S)).map _

theorem query_matrix_resources (S : ℕ) (hS : 0 < S) :
    IndexedCost (fun t (_ : Unit) => queryMatrixProgram S t) := by
  have count := (Decryption.instruction_degree S).succIndex
  have same (t : ℕ) : (KeyFront.fromPredicate S (t+1)).flat = KeyFront.predicateProgram S (t+1) := rfl
  have parser : IndexedCost (fun t (_ : Unit) => KeyFront.predicateProgram S (t+1)) :=
    straight_family (fun t => (same t) ▸ (KeyFront.fromPredicate_count S (t+1)).1)
      (by simp only [← same,(KeyFront.fromPredicate_count ..).2]; exact count)
  have rows := (row_append_cost S hS).unroll (fun t => List.finRange (columns (m S t)))
    (by simpa only [List.length_finRange] using (columns_upper S).succIndex) (cp 0 0) rfl
  have eq (t) (is : List (RowsAt S t)) :
      is.foldr (fun i acc => (appendSelectedRow S t i).seq acc) (cp 0 0) = selectedMatrixRows S t is := by
    induction is with
    | nil => rfl
    | cons i is ih => simp only [List.foldr_cons,ih,selectedMatrixRows]
  simp only [eq] at rows
  unfold queryMatrixProgram first
  apply IndexedCost.seq _ rows
  apply IndexedCost.map
  exact (parser.map _).seq ((IndexedCost.fixed (cp 1 3) rfl).seq (IndexedCost.fixed (clr 3) rfl))

private theorem prepare_cost (S : ℕ) (hS : 0 < S) :
    IndexedCost (fun t (_ : Unit) => prepareAnswer S t) := by
  obtain ⟨L,hL,fits⟩ := proposal_template_capacity S hS
  let cnt := ((PolyCost.const 90).mul (hL.succIndex.add (PolyCost.const 1))).add (PolyCost.const 1)
  unfold prepareAnswer first second
  apply IndexedCost.seq
  · exact ((query_matrix_resources S hS).seq ((append_cost _ _ (field_degrees S hS).1.succIndex).map _)).map _
  apply IndexedCost.seq
  · apply IndexedCost.map
    apply IndexedCost.straight cnt (fun _ _ => setTapes_loopFree ..)
    intro t _
    apply setTapes_count
    intro i
    exact fits (t+1) ⟨i.val,Nat.lt_trans i.isLt (by decide : 90 < 101)⟩
  apply IndexedCost.seq
  · exact IndexedCost.fixed _ rfl
  · exact IndexedCost.fixed _ rfl

private structure PolyProgram (p : ℕ → Tape.Prog j) : Prop where
  size : ∃ a, PolyCost (fun t => (p t).size) a
  run {L : ℕ → ℕ} {e} : PolyCost L e →
    (∃ a, PolyCost (fun t => (p t).timeBound (L t)) a) ∧
    ∃ b, PolyCost (fun t => (p t).lenBound (L t)) b

private theorem from_index {p : ℕ → Tape.Prog j} (h : IndexedCost (fun t (_ : Unit) => p t)) :
    PolyProgram p := by
  unfold IndexedCost at h
  obtain ⟨A,a,d,ha,run⟩ := h
  refine ⟨⟨_,ha.mono fun t => (run t ()).size⟩,?_⟩
  intro L e hl
  exact ⟨⟨_,(ha.mul (((hl.add ha).add (PolyCost.const 1)).pow d)).mono fun t => (run t ()).clock _⟩,
    ⟨_,(hl.add ha).mono fun t => (run t ()).space _⟩⟩

private theorem poly_seq {p q : ℕ → Tape.Prog j} (hp : PolyProgram p) (hq : PolyProgram q) :
    PolyProgram (fun t => (p t).seq (q t)) := by
  obtain ⟨_,sp⟩ := hp.size
  obtain ⟨_,sq⟩ := hq.size
  refine ⟨⟨_,sp.add sq⟩,?_⟩
  intro L e hl
  obtain ⟨⟨_,tp⟩,_,lp⟩ := hp.run hl
  obtain ⟨⟨_,tq⟩,lq⟩ := hq.run lp
  exact ⟨⟨_,tp.add tq⟩,lq⟩

private theorem poly_if {p q : ℕ → Tape.Prog j} (i : Fin j) (hp : PolyProgram p) (hq : PolyProgram q) :
    PolyProgram (fun t => .ifBlank i (p t) (q t)) := by
  obtain ⟨_,sp⟩ := hp.size
  obtain ⟨_,sq⟩ := hq.size
  refine ⟨⟨_,(sp.add sq).add (PolyCost.const 1)⟩,?_⟩
  intro L e hl
  obtain ⟨⟨_,tp⟩,_,lp⟩ := hp.run hl
  obtain ⟨⟨_,tq⟩,_,lq⟩ := hq.run hl
  exact ⟨⟨_,(tp.max tq).add (PolyCost.const 1)⟩,⟨_,lp.max lq⟩⟩

private theorem fair_key (ports : Fin 90 → Fin k) :
    PolyProgram (fun _ => Tape.Prog.map ports ProgKey.keyTrySimCoinsP) := by
  refine ⟨⟨_,PolyCost.const _⟩,?_⟩
  intro L e hl
  let tail := ProgKey.keyTrySimP.seq (clr 3)
  let clock := ((PolyCost.const 23).mul ((hl.add (PolyCost.const 1)).pow 2)).add
    ((PolyCost.const tail.tbC).mul ((((PolyCost.const 2).mul hl).add (PolyCost.const 1)).pow tail.tbD))
  simp only [timeBound_map,lenBound_map]
  exact ⟨⟨_,clock.mono fun t => ProgKey.timeBound_keyTrySimCoinsP _⟩,
    ⟨_,((PolyCost.const 2).mul hl).mono fun t => ProgKey.lenBound_keyTrySimCoinsP_le _⟩⟩

private theorem cutoff_degree (S : ℕ) : PolyCost (fun t => predicateBound S (t+1)) 2 := by
  have idx := PolyCost.index.succIndex
  have attr := (PolyCost.const 8).mul idx
  let gates := (PolyCost.const 5).add (idx.mul (PolyCost.const (S*1020)))
  exact gates.mul (((PolyCost.const 2).mul (attr.add gates)).add (PolyCost.const 2))

private theorem selected_key_program (S : ℕ) (hS : 0 < S) : PolyProgram (selectedKeyProgram S) := by
  unfold selectedKeyProgram
  apply poly_seq
  · exact from_index (straight_family (fun t => TableFront.prepP_loopFree ..)
      (((TableFront.prepBound_degree S).succIndex).mono fun t => TableFront.prepP_pcount_le ..))
  unfold rawKeyProgram
  apply poly_seq
  · exact from_index ((IndexedCost.fixed (cp 2 1) rfl).seq (tails_cost _ (cutoff_degree S)))
  apply poly_seq
  · apply poly_if
    · exact poly_seq (from_index (prepare_cost S hS)) (fair_key _)
    · exact from_index (IndexedCost.fixed _ rfl)
  · apply from_index
    apply IndexedCost.seq
    · exact IndexedCost.fixed _ rfl
    · exact straight_family (fun _ => setTapes_loopFree ..) (PolyCost.const _)

/-- The key handler pays for each trapdoor matrix row, every workspace reset, the
proposal coins and the final copy, on the parser's actual two-tape input bound. -/
theorem selected_key_input_resources (S : ℕ) (hS : 0 < S) (j : Step) :
    ∃ a b, PolyCost (fun t => (selectedKeyProgram S t).size) a ∧
      PolyCost (fun t => (selectedKeyProgram S t).timeBoundT (keyInput S t hS j)) b := by
  let sig t := PE.Generic.sigBound (selectedCodes S t hS) (rowBits S (t+1) j)
  have hs : PolyCost sig 23 := (selected_state_degree S hS j).mono fun _ => Nat.sub_le ..
  have cap := hs.max (cutoff_degree S)
  have poly := selected_key_program S hS
  obtain ⟨a,sz⟩ := poly.size
  obtain ⟨b,time⟩ := (poly.run cap).1
  refine ⟨a,b,sz,time.mono fun t => (Tape.Prog.timeBoundT_mono _ ?_).trans (Tape.Prog.timeBoundT_const_le _ _)⟩
  intro i
  change io2 (R := 632) (sig t) (predicateBound S (t+1)) 0 i ≤ _
  simp only [io2]
  split_ifs <;> first | exact Nat.le_max_left .. | exact Nat.le_max_right ..

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids
