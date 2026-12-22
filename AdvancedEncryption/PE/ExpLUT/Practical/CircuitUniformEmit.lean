import PE.ExpLUT.Practical.CircuitUniformInput
import PE.ExpLUT.Practical.CircuitUniformSetup

/-! Constructive emission for any stage. The file stores two source tags,
four truth bits and a destination per Boolean operation, then the success
flag and ordered output sources. The input reader is fixed by the header. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet
open ExpLUTSaved.EncNet (Frame readAll startStore copy_length AllWords cells gates charge)
open FinitePE

variable {S α : Type} {G H : Ctx S} {u m n r : ℕ}

def width (m n u : ℕ) := m+n+1+u
abbrev File (m n u : ℕ) := Recipe.Body (width m n u)

def expand (b : File m n u) : List (Gate (width m n u+1)) :=
  readAll (m := m) (n := n) (r := width m n u) (by unfold width; omega) ++ Recipe.emit b

structure Valid (s : Stage) (u : ℕ) (b : File s.coinCount s.inputBound u) : Prop where
  operations : b.steps.length ≤ u
  outputs : b.outputs.length = s.outputBound
  fresh : b.steps.map (fun i => i.dst.val) = List.range' (s.coinCount+s.inputBound+1) b.steps.length
  evaluates : ∀ x w : List Bool, w.length = s.coinCount → eval x (expand b) w = s.eval x w

variable {s : Stage} {b : File s.coinCount s.inputBound u}

def Valid.circuit (v : Valid s u b) : Circuit s :=
  ⟨_,expand b,fun x c _ h => v.evaluates x c h⟩

theorem Valid.length (v : Valid s u b) :
    (expand b).length ≤ gates s.inputBound u s.outputBound := by
  rw [expand,List.length_append,Recipe.emit_length,readAll,List.length_append,copy_length,
    List.length_singleton,v.outputs]
  have := v.operations
  unfold gates
  omega

theorem Valid.complete (v : Valid s u b) : ExpLUTSaved.KeyNet.Complete s u v.circuit := by
  let C := v.circuit
  have w : AllWords C := v.evaluates
  have gl : C.gates.length ≤ gates s.inputBound u s.outputBound := v.length
  have bnd : CoinLoader.Gates.bound C ≤ ExpLUTSaved.KeyNet.steps s u := by
    unfold CoinLoader.Gates.bound
    exact Nat.add_le_add_right (Nat.mul_le_mul gl le_rfl) _
  have e : 2*(s.coinCount+1)+CoinLoader.Gates.bound C*2 ≤ ExpLUTSaved.KeyNet.states s u :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ bnd) _
  have res := resources C
  refine ⟨w,fun x => (ExpLUTSaved.EncNet.allLaw w x).1,?_,gl,rfl,res.2.1.trans e,
    res.1.trans (Nat.add_le_add_left (Nat.add_le_add_left bnd _) _),
    res.2.2.trans ?_,(cost_le C).trans ?_⟩
  · intro x tape ht
    change tape.length = s.coinCount+(s.coinCount+2+(program C).time) at ht
    have l := (ExpLUTSaved.EncNet.allLaw w x).2 (tape.take s.coinCount) (tape.drop s.coinCount)
      (by rw [List.length_take]; omega) (by rw [List.length_drop]; omega)
    rwa [List.take_append_drop] at l
  · exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e)) (Nat.add_le_add_left e _)
  · unfold charge costBound stateBound bound
    dsimp only
    gcongr <;> exact le_rfl

def outputs (r : ℕ) (os : List (Ref G)) :=
  os.map (fun i => i.2.src.decode r)

private theorem emit_outputs {s : S → Store} {ok : Sig S} (hs : Layout G s)
    (le : G.len ≤ r) (ho : ∀ t, (s t).acc = ok t) (x : S → List Bool)
    (os : List (Ref G)) (t : S) :
    (((outputs r os).map Recipe.emitIf).foldl (evalGate (x t)) (s t)).out =
      (s t).out ++ (if ok t then os.map (fun a => a.1 t) else []) := by
  induction os generalizing s with
  | nil => simp [outputs]
  | cons a os ih =>
    let g := Recipe.emitIf (a.2.src.decode r)
    have l := ih (s := fun t => evalGate (x t) (s t) g) hs ho
    change ((g::(outputs r os).map Recipe.emitIf).foldl (evalGate (x t)) (s t)).out = _
    rw [List.foldl_cons,l]
    cases he : ok t <;> simp [g,Recipe.emitIf,evalGate,update,a.2.read hs le,ho,he]

@[macro_inline] def emit {c : Codec α} {run : Frame m n → Option α}
    (p : Build (EncNet.initial m n) u (Encoded c) run) : File m n u :=
  ⟨p.2.1.code.map (Instr.decode _),p.2.2.1.src.decode _,outputs _ p.2.2.2.2.1.1⟩

theorem emit_valid {c : Codec α} {run : Frame s.coinCount s.inputBound → Option α}
    (p : Build (EncNet.initial s.coinCount s.inputBound) u (Encoded c) run)
    (bits : c.bits = s.outputBound)
    (he : ∀ t, c.put (run t) = s.eval t.2.val t.1.val) :
    Valid s u (emit p) := by
  obtain ⟨D,l,b,y,⟨os,h⟩,e⟩ := p
  let m := s.coinCount
  let n := s.inputBound
  let r := width m n u
  have hr : m+n ≤ r := by unfold r width; omega
  have len : D.len ≤ r := by
    rw [l.exactLen]
    exact Nat.add_le_add_left l.bound _
  obtain ⟨h0,empty⟩ := EncNet.start_spec hr
  let x (t : Frame m n) := t.2.val
  obtain ⟨w,f⟩ := l.sound x h0 len
  let mid (t : Frame m n) := execute r l.code (startStore hr t) (x t)
  let g := Recipe.load (b.src.decode r)
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [emit,List.length_map] using l.bound
  · let t : Frame m n := (⟨List.replicate m false,by simp⟩,⟨[]⟩)
    rw [←bits]
    simpa only [emit,outputs,List.length_map,c.code.length] using congrArg List.length (h t)
  · change (l.code.map (Instr.decode r)).map _ =
      List.range' (EncNet.initial m n).len (l.code.map (Instr.decode r)).length
    rw [List.length_map,←l.fresh,List.map_map]
    apply List.map_congr_left
    intro i hi
    have d := List.mem_map_of_mem (f := Instr.dst) hi
    rw [l.fresh,List.mem_range'] at d
    obtain ⟨a,ha,e⟩ := d
    rw [l.exactLen] at len
    exact min_eq_left (by omega : i.dst ≤ r)
  · intro a c₀ ha
    let t : Frame m n := (⟨c₀,ha⟩,⟨a⟩)
    have z := emit_outputs (s := fun t => evalGate (x t) (mid t) g)
      (ok := fun t => (run t).isSome) w len (b.read w len) x os t
    unfold eval expand Recipe.emit
    rw [List.foldl_append,List.foldl_append,List.foldl_cons]
    change (((outputs r os).map Recipe.emitIf).foldl (evalGate (x t)) (evalGate (x t) (mid t) g)).out =
      s.eval (x t) t.1.val
    rw [z,h]
    have ho : (evalGate (x t) (mid t) g).out = [] := by
      simp only [g,Recipe.load,evalGate,update,mid,Option.toList_none,List.append_nil,f,empty]
    rw [ho,List.nil_append,← show c.put (run t) = _ from he t]
    by_cases hv : (run t).isSome
    · simp [e t hv,Codec.put]
    · simp [Option.not_isSome_iff_eq_none.mp hv,Codec.put]

end ExpLUTSaved.Uniform
