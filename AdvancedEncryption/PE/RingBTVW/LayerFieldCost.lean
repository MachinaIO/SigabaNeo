import PE.RingBTVW.LayerGateSum
import PE.RingBTVW.LayerCipherLoaderCost

namespace AdvancedEncryption.RingBTVW.LayerProgram.FieldCost

open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo Family

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
attribute [local irreducible] PolyCost

private abbrev slotCount (N k : ℕ) := (Enum.list (α := BI N k)).length
private theorem slot_eq (N k : ℕ) : slotCount N k = 2*((2*k)*(k*N)) := by
  simp only [slotCount,BI,Enum.length_prod,RingBTVW.Algo.len_fin]

private def positions (N k : ℕ) := 2*k*(k*(N*slotCount N k))
private abbrev install (N K V off : ℕ) := setTapes (fieldStore N K V off []) fieldTapes
private def limit (N K V off : ℕ) :=
  let k := K+1
  let w := publicRowBits N K
  positions N k + K + N + N*K + k + 2*k + 2*k*N + w + 2*k*w + 1 + slotCount N k + V + off

private theorem fits (N K V off : ℕ) (i : Fin 86) :
    (fieldStore N K V off [] i).length ≤ limit N K V off := by
  by_cases pos : i = 2
  · subst i; rw [field_positions_length]; dsimp only [limit,positions,slotCount]; omega
  unfold fieldStore
  split
  · simp
  · exact (pos (Fin.ext (by assumption))).elim
  · simp only [List.length_replicate]
    split <;> first | (dsimp only [limit]; omega) |
      (change slotCount N (K+1) ≤ _; dsimp only [limit]; omega)

private theorem input {j} (u : Fin 86 ↪ Fin j) (N K V off : ℕ) (l : Fin j → ℕ) :
    let entry := (map u (install N K V off)).lenBoundT l
    entry ∘ u ≤ ℓKS (supB entry) N K 1 (K+1) (slotCount N (K+1)) V off (l (u 1)) (positions N (K+1)) := by
  intro entry i
  change (map u (install N K V off)).lenBoundT l (u i) ≤ _
  rw [lenBoundT_map_apply]
  by_cases pos : i = 2
  · subst i
    simp only [install,setTapes_lengths,show (2 : Fin 86) ∈ fieldTapes by decide,ite_true,field_positions_length]
    exact le_rfl
  have lengths := congrFun (setTapes_lengths (fieldStore N K V off []) fieldTapes (l ∘ u)) i
  change (install N K V off).lenBoundT (l ∘ u) i ≤ _
  rw [lengths]
  by_cases main : i = 1
  · subst i; simp [fieldTapes,ℓKS]
  rw [ite_eq_left (by simp [fieldTapes,main])]
  by_cases big : 18 ≤ i.val
  · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le big
    simp only [fieldStore,hz,Nat.add_comm 18 z]
    exact Nat.zero_le _
  rcases i with ⟨a,ha⟩
  change ¬ 18 ≤ a at big
  interval_cases a <;> first | contradiction | exact Nat.zero_le _ |
    simp [fieldStore,ℓKS,publicRowBits,List.length_replicate,slotCount]

private theorem slot_degree (S : ℕ) :
    PolyCost (fun n => slotCount (degree (parameterIndex S n)) (digits (parameterIndex S n))) 8 := by
  simp only [slot_eq]
  exact (PolyCost.const 2).mul (((PolyCost.const 2).mul (digits_upper S)).mul
    ((digits_upper S).mul (ring_upper S)))

theorem install_count_degree (S : ℕ) (V off : ℕ → ℕ)
    (hv : PolyCost V 8) (ho : PolyCost off 8) :
    PolyCost (fun n => (install (degree (parameterIndex S n)) (modulusBits (parameterIndex S n))
      (V n) (off n)).pcount) 16 := by
  let m := parameterIndex S
  let N n := degree (m n)
  let K n := modulusBits (m n)
  let k n := digits (m n)
  let init n := install (N n) (K n) (V n) (off n)
  have hn : PolyCost N 4 := ring_upper S
  have hk : PolyCost K 2 := width_upper S
  have hd : PolyCost k 2 := digits_upper S
  have hw : PolyCost (fun n => slotCount (N n) (k n)) 8 := slot_degree S
  have hp : PolyCost (fun n => positions (N n) (k n)) 16 :=
    ((PolyCost.const 2).mul hd).mul (hd.mul (hn.mul hw))
  have hlim : PolyCost (fun n => limit (N n) (K n) (V n) (off n)) 16 := by
    have two := (PolyCost.const 2).mul hd
    have row := two.mul (hn.mul hk)
    exact hp.add hk |>.add hn |>.add (hn.mul hk) |>.add hd |>.add two |>.add (two.mul hn)
      |>.add row |>.add (two.mul row) |>.add (PolyCost.const 1) |>.add hw |>.add hv |>.add ho
  have count : PolyCost (fun n => (init n).pcount) 16 :=
    (((PolyCost.const fieldTapes.length).mul (hlim.add (PolyCost.const 1))).add (PolyCost.const 1)).mono
      (fun n => setTapes_count _ _ (fits (N n) (K n) (V n) (off n)) _)
  exact count

theorem program_size (S : ℕ) (V off : ℕ → ℕ) (hv : PolyCost V 8) (ho : PolyCost off 8) :
    PolyCost (fun n => (fieldBlock (degree (parameterIndex S n)) (modulusBits (parameterIndex S n))
      (V n) (off n)).size) 16 :=
  (polySize_of_pcount _ (fun n => setTapes_loopFree ..) (install_count_degree S V off hv ho)).add
    (PolyCost.const keySumP.size)

/-- The whole matrix field projection on the physical machine, including its
unary position table and all sweeps over the other live tapes. -/
theorem bounds {j} (S : ℕ) (u : Fin 86 ↪ Fin j) (V off : ℕ → ℕ)
    (hv : PolyCost V 8) (ho : PolyCost off 8) (l : ℕ → Fin j → ℕ)
    (ambient : PolyCost (fun n => supB (l n)) 17) :
    PolyCost (fun n => let m := parameterIndex S n
      (map u (fieldBlock (degree m) (modulusBits m) (V n) (off n))).timeBoundT (l n)) 41 ∧
    PolyCost (fun n => let m := parameterIndex S n
      supB ((map u (fieldBlock (degree m) (modulusBits m) (V n) (off n))).lenBoundT (l n))) 17 := by
  let m := parameterIndex S
  let N n := degree (m n)
  let K n := modulusBits (m n)
  let k n := digits (m n)
  let init n := install (N n) (K n) (V n) (off n)
  let entry n := (map u (init n)).lenBoundT (l n)
  have hn : PolyCost N 4 := ring_upper S
  have hk : PolyCost K 2 := width_upper S
  have hd : PolyCost k 2 := digits_upper S
  have hw : PolyCost (fun n => slotCount (N n) (k n)) 8 := slot_degree S
  have hp : PolyCost (fun n => positions (N n) (k n)) 16 :=
    ((PolyCost.const 2).mul hd).mul (hd.mul (hn.mul hw))
  have count := install_count_degree S V off hv ho
  have first := BggLoaderCost.mapped_straight_cost u init l
    (fun n => setTapes_loopFree ..) count ambient
  let env n := KST.ksVars (supB (entry n)) (N n) (K n) 1 (k n) (slotCount (N n) (k n))
    (V n) (off n) (l n (u 1)) (positions (N n) (k n))
  have params : Degrees env [17,4,2,0,2,8,8,8,17,16] :=
    .cons first.2 <| .cons hn <| .cons hk <| .cons (PolyCost.const 1) <| .cons hd <| .cons hw <|
    .cons hv <| .cons ho <| .cons (ambient.mono (fun _ => le_supB _ _)) <| .cons hp .nil
  have sweeps := (params.polyCost KST.wKS).weaken (show pDegree [17,4,2,0,2,8,8,8,17,16] KST.wKS ≤ 24 by decide +kernel)
  constructor
  · apply (first.1.add (((((PolyCost.const 2).mul first.2).add (PolyCost.const 3))).mul sweeps)).mono
    intro n
    apply Nat.add_le_add_left
    apply (sound_of_check KST.check_keySumP (env n) j u u.injective (entry n) _ (le_supB _)).2
    exact (input u (N n) (K n) (V n) (off n) (l n)).trans (fun i => ℓKS_le _ _ _ _ _ _ _ _ _ _ i)
  · apply first.2.mono
    intro n
    apply Finset.sup_le
    intro i _
    have keep : keySumP.NoGrow := by change keySumP.noGrowB = true; decide +kernel
    exact lenBoundT_le_const _ (keep.map u) (le_supB (entry n)) i

/-- The projection clock and full BGG output space depend on the entry space alone. -/
theorem projection_after_loop {j} (S : ℕ) (u : Fin 256 ↪ Fin j) (l : ℕ → Fin j → ℕ)
    (ambient : PolyCost (fun n => supB (l n)) 17) :
    let N n := degree (parameterIndex S n)
    let K n := modulusBits (parameterIndex S n)
    let loop := map u (ValVM.compileA cipherTopCert (ValVM.rloopC ValVM.nandC)).toX.flat
    let field n := fieldBlock (N n) (K n)
      (lenA (N n) (K n) (K n+1) 1 + lenA (N n) (K n) (K n+1) 1 + N n*K n)
      (publicRowBits (N n) (K n))
    PolyCost (fun n => (map (projectionPorts.trans u) (field n)).timeBoundT (loop.lenBoundT (l n))) 41 ∧
      PolyCost (fun n => supB ((map u (bggProgram (N n) (K n))).lenBoundT (l n))) 17 := by
  let m := parameterIndex S
  let K n := modulusBits (m n)
  let N n := degree (m n)
  let row n := publicRowBits (N n) (K n)
  let stride n := lenA (N n) (K n) (K n+1) 1 + lenA (N n) (K n) (K n+1) 1 + N n*K n
  have bits := (ring_upper S).mul (width_upper S)
  have hr : PolyCost row 8 := ((PolyCost.const 2).mul (digits_upper S)).mul bits
  have hr' : PolyCost (fun n => lenA (N n) (K n) (K n+1) 1) 8 :=
    ((PolyCost.const 1).mul ((PolyCost.const 2).mul (digits_upper S))).mul bits
  have hs : PolyCost stride 8 := (hr'.add hr').add bits
  let st := stepSpec_simTop 1 1 1 1
  have step : ValVM.VStep _ _ _ _ := ⟨st.noGrow,st.pre_upd,st.run_eq,st.len⟩
  have keep := ValVM.noGrow_flat_compileA cipherTopCert step (ValVM.rloopC ValVM.nandC)
  have loopSpace := ambient.mono (f := fun n => supB ((map u (ValVM.compileA cipherTopCert
      (ValVM.rloopC ValVM.nandC)).toX.flat).lenBoundT (l n))) (fun n =>
      Finset.sup_le (fun i _ => lenBoundT_le_const _ (keep.map u) (le_supB (l n)) i))
  have proj := bounds S (projectionPorts.trans u) stride row hs hr _ loopSpace
  dsimp only
  simp only [bggProgram,map,map_map,lenBoundT]
  exact proj

/-- On the physical ciphertext bank the projection follows the compiled
register loop. Its complete clock and final space follow from the corresponding
bounds at the loop exit. -/
theorem bgg_program {j d} (S : ℕ) (u : Fin 256 ↪ Fin j) (l : ℕ → Fin j → ℕ)
    (loopTime : PolyCost (fun n => (map u (ValVM.compileA cipherTopCert
      (ValVM.rloopC ValVM.nandC)).toX.flat).timeBoundT (l n)) d)
    (ambient : PolyCost (fun n => supB (l n)) 17) :
    let p n := map u (bggProgram (degree (parameterIndex S n)) (modulusBits (parameterIndex S n)))
    PolyCost (fun n => (p n).timeBoundT (l n)) (max d 41) ∧
      PolyCost (fun n => supB ((p n).lenBoundT (l n))) 17 := by
  have proj := projection_after_loop S u l ambient
  refine ⟨?_,proj.2⟩
  simp only [bggProgram,map,map_map,timeBoundT]
  exact loopTime.add proj.1

/-- Clock of the BGG register interpreter on the actual Dec loader output. -/
noncomputable def loadedClock (S : ℕ) (hS : 0 < S) (n : ℕ) :=
  (map DecLayout.bggPort (ValVM.compileA cipherTopCert (ValVM.rloopC ValVM.nandC)).toX.flat).timeBoundT
    ((BggLoaderCost.familyLoaders S n).lenBoundT (Decryption.circuitEntry S hS n))

theorem loadedClock_le_decryption (S n : ℕ) (hS : 0 < S) :
    loadedClock S hS n ≤ (Decryption.machine S n hS).time := by
  let m := parameterIndex S n
  let N := degree m
  let K := modulusBits m
  let c := config m (predicateBound S n)
  let f := (RingBTVW.Prog.decFinB (digit_capacity m) c n).flat
  let l := (BggLoaderCost.familyLoaders S n).lenBoundT (Decryption.circuitEntry S hS n)
  have tail : loadedClock S hS n ≤ (finishRowProgram N K f).timeBoundT l := by
    exact DecLayout.bgg_loop_clock_le N K f l
  rw [BggLoaderCost.machine_clock]
  exact ((tail.trans (Nat.le_add_left ..)).trans (Nat.le_add_left ..)).trans (Nat.le_add_right ..)

end AdvancedEncryption.RingBTVW.LayerProgram.FieldCost
