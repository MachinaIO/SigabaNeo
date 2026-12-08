import PE.RingBTVW.LayerFieldCost
import SigabaNeoStd.Machines.Prog.FirstRoundLower

namespace AdvancedEncryption.RingBTVW.LayerProgram.FieldCost

open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices SigabaNeo.Lattices.Algo Family

private def port : Fin 86 ↪ Fin 796 :=
  projectionPorts.trans ⟨DecLayout.bggPort, by
    intro i j h
    exact Fin.ext (by simpa [DecLayout.bggPort] using congrArg Fin.val h)⟩

private def lowerDegrees (i : Fin 796) : ℕ :=
  if i = 0 then 18 else if i = port 4 then 5 else if i = port 6 ∨ i = port 7 then 3
  else if i = port 15 ∨ i = port 16 then 9 else 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
private theorem projection_floor : 42 ≤ (FirstRound.analyzeAt 0 (map port keySumP) lowerDegrees).1 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem field_floor (S n : ℕ) (hS : 0 < S) (l : Fin 796 → ℕ) (data : n^17 ≤ l 0) :
    let m := parameterIndex S n
    let N := degree m
    let K := modulusBits m
    let V := lenA N K (K+1) 1 + lenA N K (K+1) 1 + N*K
    n^41 ≤ (map port (fieldBlock N K V (publicRowBits N K))).timeBoundT l := by
  intro m N K V
  by_cases zero : n = 0
  · simp [zero]
  have hn : 1 ≤ n := by omega
  have hs := scale_ge_layers S n hS
  have hK : n^2 ≤ K := (Nat.pow_le_pow_left hs 2).trans
    ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 27)).trans_eq (modulusBits_eq m).symm)
  have hN : n^4 ≤ N := (Nat.pow_le_pow_left hs 4).trans
    ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 36)).trans_eq (degree_eq m).symm)
  have hslot : n^8 ≤ (Enum.list (α := BI N (K+1))).length := by
    simp only [BI,Enum.length_prod,RingBTVW.Algo.len_fin]
    calc n^8 = 1*((1*n^2)*(n^2*n^4)) := by ring
         _ ≤ _ := by gcongr <;> omega
  have hV : n^8 ≤ V := by
    have kv := Nat.mul_le_mul hK (Nat.mul_le_mul hN hK)
    dsimp only [V,lenA]
    rw [show n^8 = n^2*(n^4*n^2) by ring]
    exact kv.trans ((Nat.mul_le_mul_right _ (show K ≤ 1*(2*(K+1)) by omega)).trans (by omega))
  let init := setTapes (fieldStore N K V (publicRowBits N K) []) fieldTapes
  let entry := (map port init).lenBoundT l
  have outside : ∀ i, port i ≠ 0 := fun i => by
    intro eq
    have v := congrArg Fin.val eq
    change 256+(28+(projectionPorts i).val) = 0 at v
    omega
  have keep : entry 0 = l 0 := lenBoundT_of_preserves 0 _ (preserves_map_of_not_mem outside init) _
  have static (i : Fin 86) (hi : i ∈ fieldTapes) :
      entry (port i) = (fieldStore N K V (publicRowBits N K) [] i).length := by
    change (map port init).lenBoundT l (port i) = _
    rw [lenBoundT_map_apply,show init = _ from rfl,setTapes_lengths]
    exact ite_eq_left hi
  have fit (i : Fin 796) : FirstRound.value n (lowerDegrees i) ≤ entry i := by
    unfold lowerDegrees
    split_ifs with a b c d
    · subst i; exact data.trans_eq keep.symm
    · subst i; rw [static 4 (by decide)]; simpa [fieldStore,FirstRound.value] using hN
    · rcases c with rfl | rfl <;> rw [static _ (by decide)] <;> simp [fieldStore,FirstRound.value] <;> omega
    · rcases d with rfl | rfl
      · rw [static _ (by decide)]
        change n^8 ≤ (List.replicate (Enum.list (α := BI N (K+1))).length false).length
        simpa only [List.length_replicate] using hslot
      · rw [static _ (by decide)]
        change n^8 ≤ (List.replicate V false).length
        simpa only [List.length_replicate] using hV
    · exact Nat.zero_le _
  have h := (FirstRound.soundAt 0 hn (map port keySumP) lowerDegrees entry fit).1
  have floor := projection_floor
  generalize (FirstRound.analyzeAt 0 (map port keySumP) lowerDegrees).1 = d at floor h
  cases d with
  | zero => omega
  | succ d =>
    exact ((Nat.pow_le_pow_right hn (show 41 ≤ d by omega)).trans h).trans (Nat.le_add_left ..)

open SigabaNeo.Tape.ValVM SigabaNeo.Tape.Sym PE.TapeBanks

set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
attribute [local irreducible] PolyCost

private abbrev bundleWidth (N K k : ℕ) := lenA N K k 1 + lenA N K k 1 + N*K

private noncomputable def loaded (S n : ℕ) (hS : 0 < S) :=
  (BggLoaderCost.familyLoaders S n).lenBoundT (Decryption.circuitEntry S hS n)

private def interpreter :=
  map DecLayout.bggPort (compileA cipherTopCert (rloopC nandC)).toX.flat

/-- The field projection at its actual position in the clocked Dec program. -/
noncomputable def projectionClock (S : ℕ) (hS : 0 < S) (n : ℕ) :=
  let m := parameterIndex S n
  let N := degree m
  let K := modulusBits m
  (map port (fieldBlock N K (bundleWidth N K (K+1)) (publicRowBits N K))).timeBoundT
    (interpreter.lenBoundT (loaded S n hS))

private theorem retain {k} (u : Fin k → Fin 796) (hu : ∀ i, u i ≠ 0)
    (p : Tape.Prog k) (l : Fin 796 → ℕ) :
    l 0 = (map u p).lenBoundT l 0 :=
  (lenBoundT_of_preserves 0 _ (preserves_map_of_not_mem hu p) l).symm

theorem projection_lower (S n : ℕ) (hS : 0 < S) :
    n^41 ≤ projectionClock S hS n := by
  let m := parameterIndex S n
  let N := degree m
  let K := modulusBits m
  let p := bggLoader S n N K (columns m)
  let q := gswLoader S n N K
  let front := Decryption.circuitEntry S hS n
  have awayB (i : Fin 256) : DecLayout.bggPort i ≠ 0 := by intro eq; have := congrArg Fin.val eq; change 256+(28+i.val) = 0 at this; omega
  have awayG (i : Fin 256) : DecLayout.gswPort i ≠ 0 := by intro eq; have := congrArg Fin.val eq; change 256+(28+(256+i.val)) = 0 at this; omega
  have data : n^17 ≤ (loaded S n hS) 0 :=
    ((Decryption.circuit_entry_data S n hS).trans_eq (retain _ awayB p front)).trans_eq
      (retain _ awayG q ((map DecLayout.bggPort p).lenBoundT front))
  exact field_floor S n hS _ (data.trans_eq (retain _ awayB
    (compileA cipherTopCert (rloopC nandC)).toX.flat (loaded S n hS)))

theorem projection_tight (S : ℕ) (hS : 0 < S) :
    TightCost (projectionClock S hS) (.polynomial 41 (by decide)) := by
  let m := parameterIndex S
  let K n := modulusBits (m n)
  let N n := degree (m n)
  let row n := publicRowBits (N n) (K n)
  let stride n := bundleWidth (N n) (K n) (K n+1)
  have bits := (ring_upper S).mul (width_upper S)
  have hr : PolyCost row 8 := ((PolyCost.const 2).mul (digits_upper S)).mul bits
  have hr' : PolyCost (fun n => lenA (N n) (K n) (K n+1) 1) 8 :=
    ((PolyCost.const 1).mul ((PolyCost.const 2).mul (digits_upper S))).mul bits
  have hs : PolyCost stride 8 := (hr'.add hr').add bits
  let st := stepSpec_simTop 1 1 1 1
  have step : VStep _ _ _ _ := ⟨st.noGrow,st.pre_upd,st.run_eq,st.len⟩
  have keep := noGrow_flat_compileA cipherTopCert step (rloopC nandC)
  have ambient := (BggLoaderCost.both_loader_bounds S hS).2
  have space := ambient.mono (f := fun n => supB (interpreter.lenBoundT (loaded S n hS)))
    (fun n => Finset.sup_le (fun i _ =>
      lenBoundT_le_const _ (keep.map DecLayout.bggPort) (le_supB (loaded S n hS)) i))
  have upper : PolyCost (projectionClock S hS) 41 := (bounds S port stride row hs hr _ space).1
  apply TightCost.of_polynomial _ (upper.costLe (by decide)) 1
  apply Filter.Eventually.of_forall
  intro n
  rw [one_mul]
  have h := projection_lower S n hS
  convert (show (n : ℝ)^41 ≤ (projectionClock S hS n : ℝ) from by exact_mod_cast h) using 1
  all_goals first | rfl | norm_num

private theorem inside_sum (a b c d e : ℕ) : b ≤ (((a + b) + c) + d) + e := by omega

private theorem field_le_row (N K : ℕ) (f : Tape.Prog 256) (l : Fin 796 → ℕ) :
    (map port (fieldBlock N K (bundleWidth N K (K+1)) (publicRowBits N K))).timeBoundT
      (interpreter.lenBoundT l) ≤ (finishRowProgram N K f).timeBoundT l := by
  simp only [finishRowProgram,cipherRowProgram,addRegisterRows,first,second,bggProgram,map,map_map,timeBoundT_seq]
  exact inside_sum _ _ _ _ _

/-- The installed field projection contributes its full clock to each decryption. -/
theorem decryption_clock_lower (S n : ℕ) (hS : 0 < S) :
    n^41 ≤ (Decryption.machine S n hS).time := by
  let m := parameterIndex S n
  let c := config m (predicateBound S n)
  let f := (RingBTVW.Prog.decFinB (digit_capacity m) c n).flat
  have tail := (projection_lower S n hS).trans (field_le_row (degree m) (modulusBits m) f (loaded S n hS))
  rw [BggLoaderCost.machine_clock]
  exact ((tail.trans (Nat.le_add_left ..)).trans (Nat.le_add_left ..)).trans (Nat.le_add_right ..)

end AdvancedEncryption.RingBTVW.LayerProgram.FieldCost
