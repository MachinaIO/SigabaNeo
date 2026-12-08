import PE.RingBTVW.LayerRegisterClock

namespace AdvancedEncryption.RingBTVW.LayerProgram.GateLower

open SigabaNeo SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.ValVM Family

private abbrev bank := DecLayout.bggPort
private abbrev port (i : Fin 132) := bank (tS i)

private def markers (i : Fin 796) : ℕ :=
  if i = 0 then 18 else if i = port 4 then 5 else if i = port 3 ∨ i = port 7 ∨ i = port 8 then 3
  else if i = port 6 then 1 else 0

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem certificate : 34 ≤ (FirstRound.analyzeAt 0 (map port (simStepP ginvTopP)) markers).1 := by
  decide +kernel

/-- In any call with the installed loop counters and input tape still present,
the matrix product inside the top-row gadget incurs at least n^33 steps. -/
theorem step_floor (n : ℕ) (l : Fin 796 → ℕ) (data : n^17 ≤ l 0)
    (degree : n^4 ≤ l (port 4)) (bits : n^2 ≤ l (port 3))
    (rows : 1 ≤ l (port 6)) (inner : n^2 ≤ l (port 7)) (cols : n^2 ≤ l (port 8)) :
    n^33 ≤ (map port (simStepP ginvTopP)).timeBoundT l := by
  by_cases zero : n = 0
  · simp [zero]
  have hn : 1 ≤ n := by omega
  have fits i : FirstRound.value n (markers i) ≤ l i := by
    unfold markers
    split_ifs with a b c d
    · subst i; exact data
    · subst i; exact degree
    · rcases c with rfl | rfl | rfl <;> assumption
    · subst i; exact rows
    · exact Nat.zero_le _
  have h := (FirstRound.soundAt 0 hn (map port (simStepP ginvTopP)) markers l fits).1
  have cert := certificate
  generalize (FirstRound.analyzeAt 0 (map port (simStepP ginvTopP)) markers).1 = d at cert h
  cases d with
  | zero => omega
  | succ d => exact (Nat.pow_le_pow_right hn (show 33 ≤ d by omega)).trans h

private noncomputable abbrev loaded (S n : ℕ) (hS : 0 < S) :=
  (BggLoaderCost.familyLoaders S n).lenBoundT (Decryption.circuitEntry S hS n)

private theorem loaded_data (S n : ℕ) (hS : 0 < S) : n^17 ≤ loaded S n hS 0 := by
  let m := parameterIndex S n
  have awayB (i : Fin 256) : bank i ≠ 0 := by
    intro eq; have v := congrArg Fin.val eq; change 256+(28+i.val) = 0 at v; omega
  have awayG (i : Fin 256) : DecLayout.gswPort i ≠ 0 := by
    intro eq; have v := congrArg Fin.val eq; change 256+(28+(256+i.val)) = 0 at v; omega
  unfold loaded BggLoaderCost.familyLoaders DecLayout.loaders
  simp only [lenBoundT]
  rw [ lenBoundT_of_preserves 0 _ (preserves_map_of_not_mem awayG _),
    lenBoundT_of_preserves 0 _ (preserves_map_of_not_mem awayB _)]
  exact Decryption.circuit_entry_data S n hS

/-- Both sides of the physical gate cost at the parameters and tape lengths
installed by the ciphertext loaders. -/
noncomputable def gateClock (S : ℕ) (hS : 0 < S) (n : ℕ) :=
  (map port (simStepP ginvTopP)).timeBoundT (loaded S n hS)

private theorem static (S n : ℕ) (hS : 0 < S) (i : Fin 132) :
    let m := parameterIndex S n
    let N := degree m
    let K := modulusBits m
    loaded S n hS (port i) = (cipherGateStore N K (K+1) 1 (gadW N K (K+1)) i).length := by
  let m := parameterIndex S n
  have h := (BggLoaderCost.static_lengths S n (degree m) (modulusBits m) (columns m) (tS i)
    (tS_ne_tWd i GS) (tS_ne_tWd i GST) (Decryption.circuitEntry S hS n)).1
  simpa only [bggTemplate,enc_tS] using h

theorem installed_floor (S n : ℕ) (hS : 0 < S) : n^33 ≤ gateClock S hS n := by
  let m := parameterIndex S n
  have hs := scale_ge_layers S n hS
  have hk : n^2 ≤ modulusBits m := (Nat.pow_le_pow_left hs 2).trans
    ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 27)).trans_eq (modulusBits_eq m).symm)
  have hd : n^4 ≤ degree m := (Nat.pow_le_pow_left hs 4).trans
    ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 36)).trans_eq (degree_eq m).symm)
  dsimp only [m] at hk hd
  apply step_floor n _ (loaded_data S n hS)
  all_goals rw [static]
  all_goals simp [cipherGateStore]
  all_goals omega

theorem installed_tight (S : ℕ) (hS : 0 < S) :
    TightCost (gateClock S hS) (.polynomial 33 (by decide)) := by
  let e : Fin 132 ↪ Fin 796 := eS.trans ⟨bank,fun i j eq =>
    Fin.ext (by simpa [DecLayout.bggPort] using congrArg Fin.val eq)⟩
  have upper : PolyCost (gateClock S hS) 33 :=
    bgg_physical_clock S e (fun n => loaded S n hS)
      (fun n => (loaded_gate_inputs S n hS).1) (BggLoaderCost.both_loader_bounds S hS).2
      (fun n => (BggLoaderCost.circuit_reference S n hS).1)
  apply TightCost.of_polynomial _ (upper.costLe (by decide)) 1
  apply Filter.Eventually.of_forall
  intro n
  rw [one_mul]
  convert (show (n : ℝ)^33 ≤ (gateClock S hS n : ℝ) from by exact_mod_cast installed_floor S n hS) using 1
  norm_num

private abbrev reg (i : Fin 120) := bank (tWd i)
def inputDegrees (i : Fin 796) :=
  if i = 0 then 18 else if i = port 4 then 5
  else if i = port 3 ∨ i = port 7 ∨ i = port 8 then 3
  else if i = port 6 then 1
  else if i = reg 102 then 2 else if i = reg 92 then 5 else if i = reg 59 then 7
  else if i = reg 12 ∨ i = reg 13 ∨ i = reg 91 ∨ i = reg 20 then 3
  else if i = reg 90 ∨ i = reg 44 then 1 else 0

private theorem word_length (S n : ℕ) (hS : 0 < S) (j : Fin 120)
    (h1 : tWd j ≠ tWd GS) (h2 : tWd j ≠ tWd GST) :
    loaded S n hS (reg j) = (bggTemplate S n (degree (parameterIndex S n))
      (modulusBits (parameterIndex S n)) (tWd j)).length :=
  (BggLoaderCost.static_lengths S n _ _ _ (tWd j) h1 h2 (Decryption.circuitEntry S hS n)).1

theorem input_floor (S n : ℕ) (hS : 0 < S) (i : Fin 796) :
    FirstRound.value n (inputDegrees i) ≤ loaded S n hS i := by
  let m := parameterIndex S n
  have hs := scale_ge_layers S n hS
  have hk : n^2 ≤ modulusBits m := (Nat.pow_le_pow_left hs 2).trans
    ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 27)).trans_eq (modulusBits_eq m).symm)
  have hd : n^4 ≤ degree m := (Nat.pow_le_pow_left hs 4).trans
    ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 36)).trans_eq (degree_eq m).symm)
  have h6 : n^6 ≤ 2*(modulusBits m+1)*degree m+1 := by
    rw [show n^6 = n^2*n^4 by ring]
    exact (Nat.mul_le_mul (hk.trans (by omega)) hd).trans (Nat.le_succ _)
  have ht : 1 ≤ treeHeight (degree m) (modulusBits m + 1) := by
    change 1 ≤ treeHeight (degree m) (digits m)
    rw [tree_rounds]; omega
  dsimp only [m] at hk hd h6 ht
  unfold inputDegrees
  split_ifs with h0 h4 hK h1 hc hn hm hw hfixed
  · subst i; exact loaded_data S n hS
  · subst i; rw [static]; simpa [cipherGateStore,FirstRound.value] using hd
  · rcases hK with rfl | rfl | rfl <;> rw [static] <;> simp [cipherGateStore,FirstRound.value] <;> omega
  · subst i; rw [static]; simp [FirstRound.value,cipherGateStore]
  · subst i
    have c := (BggLoaderCost.circuit_counts S n hS).1
    have hmul := Nat.mul_le_mul_left n (show 1 ≤ S*1020 by omega)
    change n^1 ≤ _; rw [pow_one]; exact (show n ≤ 3+n*(S*1020) by omega).trans_eq c.symm
  · subst i; rw [word_length S n hS _ (by decide) (by decide)]
    simpa [FirstRound.value,bggTemplate,enc_tWd,wireTemplates] using hd
  · subst i; rw [word_length S n hS _ (by decide) (by decide)]
    simpa [FirstRound.value,bggTemplate,enc_tWd,wireTemplates] using h6
  · rcases hw with rfl | rfl | rfl | rfl <;> rw [word_length S n hS _ (by decide) (by decide)]
    all_goals simp [FirstRound.value,bggTemplate,enc_tWd,wireTemplates]; omega
  · rcases hfixed with rfl | rfl <;> rw [word_length S n hS _ (by decide) (by decide)]
    all_goals simp [FirstRound.value,bggTemplate,enc_tWd,wireTemplates]
    exact ht
  · exact Nat.zero_le _

end AdvancedEncryption.RingBTVW.LayerProgram.GateLower
