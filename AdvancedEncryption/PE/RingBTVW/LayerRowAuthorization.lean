import PE.RingBTVW.LayerRowSelection
import PE.RingBTVW.LayerCipherLoaderCost
import SigabaNeoStd.Machines.Prog.StraightSize
import SigabaNeoStd.Machines.Prog.FlatCertificates

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Authorization

open SigabaNeo SigabaNeo.Tape Tape.Prog PE.BranchingProgram
open KeyFront

/-- Advance the query on tape zero to the next operand and move the
wire-value cursor on tape two by the decoded index. -/
def scan : ℕ → Tape.Prog 4
  | 0 => tl 0
  | width+1 => .ifBit 0 ((tl 0).seq ((tl 2).seq (scan width))) (tl 0)

theorem scan_run (width : ℕ) (w bank cursor saved : List Bool) :
    (scan width).run ![w,bank,cursor,saved] =
      ![(readOperand width w).2,bank,cursor.drop (readOperand width w).1,saved] := by
  induction width generalizing w cursor with
  | zero => funext i; fin_cases i <;> rfl
  | succ width ih =>
    cases w with
    | nil => funext i; fin_cases i <;> rfl
    | cons bit w =>
      cases bit with
      | false => funext i; fin_cases i <;> rfl
      | true =>
        have shifted : ((tl (0 : Fin 4)).seq (tl 2)).run ![true::w,bank,cursor,saved] = ![w,bank,cursor.tail,saved] := by
          funext i; fin_cases i <;> rfl
        change (scan width).run _ = _
        rw [show (tl (2 : Fin 4)).run ((tl 0).run ![true::w,bank,cursor,saved]) = _ from shifted]
        rw [ih]
        simp [readOperand,List.drop_tail,Nat.add_comm]

private def bitBranch (i : Fin 4) (yes no : Tape.Prog 4) : Tape.Prog 4 :=
  .ifBlank i yes (.ifBit i yes no)

private theorem bitBranch_run (i : Fin 4) (yes no : Tape.Prog 4) (s : Store 4) :
    (bitBranch i yes no).run s = (if (s i).headD true then yes else no).run s := by
  simp only [bitBranch,run_ifBlank,run_ifBit]
  cases h : s i with
  | nil => rfl
  | cons b bs => cases b <;> rfl

private def writeBit (b : Bool) : Tape.Prog 4 := .prim (.snoc 1 b)

/-- The register destinations of decoded instructions increase consecutively.
Appending one bit installs the new destination. An unread register defaults to true. -/
def readGate (width : ℕ) : Tape.Prog 4 :=
  (cp 2 1).seq <| (scan width).seq <| (cp 3 2).seq <| (cp 2 1).seq <| (scan width).seq
    (bitBranch 3 (bitBranch 2 (writeBit false) (writeBit true)) (writeBit true))

theorem readGate_run (width : ℕ) (w bank c s : List Bool) :
    let a := readOperand width w
    let b := readOperand width a.2
    let x := bank.drop a.1
    let y := bank.drop b.1
    (readGate width).run ![w,bank,c,s] =
      ![b.2,bank ++ [!(x.headD true && y.headD true)],y,x] := by
  intro a b x y
  have start : (cp (2 : Fin 4) 1).run ![w,bank,c,s] = ![w,bank,bank,s] := by funext i; fin_cases i <;> rfl
  have save : (cp (3 : Fin 4) 2).run ![a.2,bank,x,s] = ![a.2,bank,x,x] := by funext i; fin_cases i <;> rfl
  have reload : (cp (2 : Fin 4) 1).run ![a.2,bank,x,x] = ![a.2,bank,bank,x] := by funext i; fin_cases i <;> rfl
  rw [readGate,run_seq,start,run_seq,scan_run,run_seq,save,run_seq,reload,run_seq,scan_run,bitBranch_run]
  change ((if x.headD true then _ else _) : Tape.Prog 4).run ![b.2,bank,y,x] = _
  cases hx : x.headD true
  · funext i; fin_cases i <;> rfl
  · simp only [ite_true,Bool.true_and,bitBranch_run]
    change ((if y.headD true then _ else _) : Tape.Prog 4).run _ = _
    cases hy : y.headD true <;> funext i <;> fin_cases i <;> rfl

def gates (width : ℕ) : ℕ → Tape.Prog 4
  | 0 => nop 0
  | count+1 => (readGate width).seq (gates width count)

private theorem lookup_drop : ∀ (xs : List Bool) (j : ℕ), (xs.drop j).headD true = xs.getD j true
  | [],j => by simp
  | _::_,0 => rfl
  | _::xs,j+1 => lookup_drop xs j

theorem gates_run (width count : ℕ) (w bank c s : List Bool) :
    ∃ w' c' s' : List Bool, (gates width count).run ![w,bank,c,s] =
      ![w',gateBank width count w bank,c',s'] := by
  induction count generalizing w bank c s with
  | zero => exact ⟨w,c,s,by funext i; fin_cases i <;> rfl⟩
  | succ count ih =>
    rw [gates,run_seq,readGate_run]
    simp only [lookup_drop,gateBank]
    exact ih ..

private def finish (bit : Bool) : Tape.Prog 4 :=
  (putW 0 [bit]).seq ((clr 1).seq ((clr 2).seq (clr 3)))

private theorem finish_run (bit : Bool) (s : Store 4) : (finish bit).run s = ![[bit],[],[],[]] := by
  funext i
  fin_cases i <;> simp [finish,run_putW,run_seq,run_clear]

/-- Authorization of a predicate word. -/
def core (S n : ℕ) : Tape.Prog 4 :=
  let count := 3+n*(S*1020)
  let evaluate := (Tape.Prog.prim (.cons 1 true)).seq <| (gates (operandWidth S n) count).seq <|
    (tailsP 1 (n*8+count)).seq (bitBranch 1 (finish false) (finish true))
  (cp 2 0).seq <| (tailsP 2 (predicateBound S n)).seq (.ifBlank 2 evaluate (finish false))

/-- Authorization of a query word: the table word is rewritten into a predicate word first. -/
def program (S n : ℕ) : Tape.Prog 4 :=
  (TableFront.prepP S n 0 2 3).seq (core S n)

theorem core_run (S t : ℕ) (x : Growing.Attribute (t+1)) (w : List Bool) :
    let n := t+1
    let e := RegisterExecution.decoded S n w
    let bit := decide (w.length ≤ predicateBound S n) && !Lattices.SLP.evalBool (inputBits x) e.predicate.1 e.predicate.2
    (core S n).run ![w,Growing.encAttribute n x,[],[]] = ![[bit],[],[],[]] := by
  intro n e bit
  let attr := Growing.encAttribute n x
  let count := 3+n*(S*1020)
  let W := operandWidth S n
  obtain ⟨rest,c,s,h⟩ := gates_run W count w (true :: attr) [] []
  have guardRun : ((cp (2 : Fin 4) 0).seq (tailsP 2 (predicateBound S n))).run ![w,attr,[],[]] =
      ![w,attr,w.drop (predicateBound S n),[]] := by
    funext j; fin_cases j <;> simp [run_seq,run_copy,run_tailsP]
  unfold core
  rw [run_seq,run_seq,show (tailsP 2 (predicateBound S n)).run ((cp 2 0).run ![w,Growing.encAttribute n x,[],[]]) = _
    from guardRun,run_ifBlank]
  change (if w.drop (predicateBound S n) = [] then _ else _) = _
  by_cases fits : w.length ≤ predicateBound S n
  · rw [ite_eq_left (List.drop_eq_nil_of_le fits)]
    have pre : (Tape.Prog.prim (.cons 1 true) : Tape.Prog 4).run ![w,attr,[],[]] = ![w,true::attr,[],[]] := by
      funext j; fin_cases j <;> rfl
    rw [List.drop_eq_nil_of_le fits,run_seq,pre,run_seq,h,run_seq,bitBranch_run]
    let B := gateBank W count w (true :: attr)
    simp only [run_tailsP,Function.update_self]
    change (if (B.drop (n*8+count)).headD true then finish false else finish true).run _ = _
    rw [lookup_drop]
    have val : Lattices.SLP.evalBool (inputBits x) e.predicate.1 e.predicate.2 = B.getD (n*8+count) true := by
      simpa only [B,attr,← input_encoding] using RegisterExecution.decoded_bit S n w (inputBits x)
    simp only [bit,decide_eq_true fits,Bool.true_and,val]
    cases B.getD (n*8+count) true <;> exact finish_run ..
  · rw [ite_eq_right (fun h => fits (List.drop_eq_nil_iff.mp h)),finish_run]
    simp [bit,fits]

theorem program_run (S t : ℕ) (x : Growing.Attribute (t+1)) (w₀ : List Bool) :
    let n := t+1
    let w := TableFront.prep S n w₀
    let e := RegisterExecution.decoded S n w
    let bit := decide (w.length ≤ predicateBound S n) && !Lattices.SLP.evalBool (inputBits x) e.predicate.1 e.predicate.2
    (program S n).run ![w₀,Growing.encAttribute n x,[],[]] = ![[bit],[],[],[]] := by
  intro n w e bit
  have rewrite : (TableFront.prepP S n 0 2 3).run ![w₀,Growing.encAttribute n x,[],[]] =
      ![w,Growing.encAttribute n x,[],[]] := by
    rw [TableFront.run_prepP S n (by decide) (by decide) (by decide) _ rfl rfl]
    funext i; fin_cases i <;> rfl
  rw [program,run_seq,rewrite]
  exact core_run S t x w

private theorem branch_cert (i : Fin 4) (p q : Tape.Prog 4) (hp : p.WF ∧ p.CoinFree) (hq : q.WF ∧ q.CoinFree) :
    (bitBranch i p q).WF ∧ (bitBranch i p q).CoinFree :=
  ⟨⟨hp.1,hp.1,hq.1⟩,Bool.and_eq_true_iff.mpr ⟨hp.2,Bool.and_eq_true_iff.mpr ⟨hp.2,hq.2⟩⟩⟩

private theorem scan_cert : ∀ width, (scan width).WF ∧ (scan width).CoinFree
  | 0 => ⟨trivial,rfl⟩
  | width+1 => by
    have h := scan_cert width
    exact ⟨⟨⟨trivial,trivial,h.1⟩,trivial⟩,by simpa [scan,CoinFree,coinFreeB,tl] using h.2⟩

private theorem gate_cert (width : ℕ) : (readGate width).WF ∧ (readGate width).CoinFree :=
  wf_coinFree_seq ⟨trivial,rfl⟩ (wf_coinFree_seq (scan_cert width) (wf_coinFree_seq ⟨trivial,rfl⟩
    (wf_coinFree_seq ⟨trivial,rfl⟩ (wf_coinFree_seq (scan_cert width)
      (branch_cert _ _ _ (branch_cert _ _ _ ⟨trivial,rfl⟩ ⟨trivial,rfl⟩) ⟨trivial,rfl⟩)))))

private theorem gates_cert (width : ℕ) : ∀ count, (gates width count).WF ∧ (gates width count).CoinFree
  | 0 => ⟨trivial,rfl⟩
  | count+1 => wf_coinFree_seq (gate_cert _) (gates_cert width count)

theorem core_cert (S n : ℕ) : (core S n).WF ∧ (core S n).CoinFree := by
  have f (b) : (finish b).WF ∧ (finish b).CoinFree :=
    wf_coinFree_seq ⟨wf_putW ..,coinFree_putW ..⟩
      (wf_coinFree_seq ⟨trivial,rfl⟩ (wf_coinFree_seq ⟨trivial,rfl⟩ ⟨trivial,rfl⟩))
  apply wf_coinFree_seq (p := cp (2 : Fin 4) 0) ⟨trivial,rfl⟩
  apply wf_coinFree_seq (p := tailsP (2 : Fin 4) (predicateBound S n)) ⟨wf_tailsP ..,coinFree_tailsP ..⟩
  have ev := wf_coinFree_seq (p := (Tape.Prog.prim (.cons 1 true) : Tape.Prog 4)) ⟨trivial,rfl⟩
    (wf_coinFree_seq (gates_cert (operandWidth S n) (3+n*(S*1020))) (wf_coinFree_seq
      ⟨wf_tailsP 1 (n*8+(3+n*(S*1020))),coinFree_tailsP ..⟩ (branch_cert 1 _ _ (f false) (f true))))
  exact ⟨⟨ev.1,(f false).1⟩,Bool.and_eq_true_iff.mpr ⟨ev.2,(f false).2⟩⟩

theorem program_cert (S n : ℕ) : (program S n).WF ∧ (program S n).CoinFree :=
  wf_coinFree_seq ⟨TableFront.prepP_wf ..,TableFront.prepP_coinFree ..⟩ (core_cert S n)

theorem selected_auth_law (S t : ℕ) (hS : 0 < S) (j : Step) (z) (x : Growing.Attribute (t+1)) (w : List Bool) :
    (program S (t+1)).law (io2 (R := 2) w (Growing.encAttribute (t+1) x) []) =
      PMF.pure (io2 (R := 2) [(selectedOracle S t hS j z).auth w x] [] []) := by
  classical
  rw [law_eq_run_of_coinFree _ (program_cert ..).2]
  have io (a b : List Bool) : io2 (R := 2) a b [] = ![a,b,[],[]] := by funext i; fin_cases i <;> rfl
  rw [io,io,program_run]
  let f := (RegisterExecution.decoded S (t+1) (TableFront.prep S (t+1) w)).predicate
  change PMF.pure ![[decide _ && !Lattices.SLP.evalBool (inputBits x) f.1 f.2],[],[],[]] =
    PMF.pure ![[decide (PE.Authorized (U := Growing.univ S hS (t+1)) (linearUseParams (t+1))
      (implementation S hS (t+1)) w x)],[],[],[]]
  rw [propext (authorized_iff_registers hS x w)]
  simp [f]

private theorem scan_count : ∀ width, (scan width).LoopFree ∧ (scan width).pcount = 4*width+1
  | 0 => ⟨trivial,rfl⟩
  | width+1 => by
    obtain ⟨free,h⟩ := scan_count width
    exact ⟨⟨⟨trivial,trivial,free⟩,trivial⟩,by simp only [scan,pcount,tl,h]; omega⟩

private theorem gates_count (width : ℕ) : ∀ count, (gates width count).LoopFree ∧
    (gates width count).pcount = count*(8*width+18)+1
  | 0 => ⟨trivial,by simp [gates,nop,pcount]⟩
  | count+1 => by
    obtain ⟨free,h⟩ := gates_count width count
    have straight : (readGate width).LoopFree :=
      ⟨trivial,(scan_count _).1,trivial,trivial,(scan_count _).1,by repeat constructor⟩
    exact ⟨⟨straight,free⟩,by
      simp only [gates,pcount,readGate,cp,bitBranch,writeBit,(scan_count _).2,h,Nat.succ_mul]; omega⟩

theorem program_free (S n : ℕ) : (program S n).LoopFree := by
  have f (b) : (finish b).LoopFree := ⟨loopFree_putW ..,trivial,trivial,trivial⟩
  exact ⟨TableFront.prepP_loopFree ..,trivial,(BggLoaderCost.tails_count ..).1,
    ⟨trivial,(gates_count ..).1,(BggLoaderCost.tails_count ..).1,f false,f false,f true⟩,f false⟩

private theorem program_count (S n : ℕ) :
    (program S n).pcount ≤ TableFront.prepBound S n + (predicateBound S n +
      (3+n*(S*1020))*(8*operandWidth S n+18) + (n*8+(3+n*(S*1020))) + 28) := by
  have h := TableFront.prepP_pcount_le (k := 4) (q := 0) (a := 2) (b := 3) S n
  simp only [program,core,pcount,cp,(BggLoaderCost.tails_count ..).2,(gates_count ..).2,bitBranch,finish,
    pcount_putW,List.length_cons,List.length_nil,clr]
  omega

/-- Clock and program-size bounds at the same query cutoff used by the game handlers. -/
theorem resources (S : ℕ) :
    PolyCost (fun n => (program S n).timeBoundT (io2 (R := 2) (predicateBound S n) (8*n) 0)) 6 ∧
    PolyCost (fun n => (program S n).size) 3 := by
  have rounds := PolyCost.index.mul (PolyCost.const (S*1020))
  have gate := (PolyCost.const 5).add rounds
  have input := (PolyCost.const 8).mul PolyCost.index
  have raw : PolyCost (predicateBound S) 2 := gate.mul (((PolyCost.const 2).mul (input.add gate)).add (PolyCost.const 2))
  have inputs : PolyCost (fun n : ℕ => 8*n) 1 := (PolyCost.const 8).mul PolyCost.index
  have count : PolyCost (fun n => (program S n).pcount) 3 := by
    refine PolyCost.mono ?_ (program_count S)
    simp only [operandWidth]
    let depth := (PolyCost.const 3).add rounds
    let n8 := PolyCost.index.mul (PolyCost.const 8)
    let width := (n8.add (PolyCost.const 1)).add depth
    exact ((TableFront.prepBound_degree S).add (((raw.add (depth.mul (((PolyCost.const 8).mul width).add
      (PolyCost.const 18)))).add (n8.add depth)).add (PolyCost.const 28))).weaken (by decide)
  refine ⟨?_,polySize_of_pcount _ (program_free S) count⟩
  apply (count.mul (((PolyCost.const 2).mul ((raw.add inputs).add count)).add (PolyCost.const 5))).mono
  intro n
  apply timeBoundT_le_pcount _ (program_free ..)
  intro i
  simp only [io2]
  split_ifs <;> omega

theorem output_width (S n : ℕ) (l : Fin 4 → ℕ) :
    (program S n).lenBoundT l = io2 (R := 2) 1 0 0 := by
  have clean (b : Bool) (u : Fin 4 → ℕ) : (finish b).lenBoundT u = io2 (R := 2) 1 0 0 := by
    funext i; fin_cases i <;> rfl
  funext i
  simp only [program,core,lenBoundT,bitBranch,clean,max_self]

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Authorization
