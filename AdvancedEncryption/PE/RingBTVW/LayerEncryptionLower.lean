import PE.RingBTVW.LayerEncryption
import PE.RingBTVW.LayerSetupLower
import PE.RingBTVW.Prog.EncCostT
import SigabaNeoStd.Machines.Prog.FirstRoundLower

/-! Lower bound from the encryption machine's schoolbook multiplication on tape 36. -/
namespace AdvancedEncryption.RingBTVW.LayerProgram.Encryption
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg Family
open AdvancedEncryption.RingBTVW.Prog
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem natP_lower {i : Fin 124} (hi : i ≠ 123) (v : ℕ) (l : Fin 124 → ℕ) :
    v ≤ (natP i 123 v).lenBoundT l i := by
  let s : Store 124 := fun _ => []
  have h := (natP i 123 v).lenBoundT_spec l s (fun _ => Nat.zero_le _)
  have m : Function.update s i (List.replicate v false) ∈ ((natP i 123 v).law s).support := by
    rw [law_natP (Ne.symm hi) v s rfl]; simp
  simpa only [Function.update_self,List.length_replicate] using h _ m i

private theorem natL_lower : ∀ (ls : List (Fin 124 × ℕ)) (l : Fin 124 → ℕ),
    (∀ p ∈ ls, p.1 ≠ 123) → (ls.map Prod.fst).Nodup →
    ∀ p ∈ ls, p.2 ≤ (natL ls).lenBoundT l p.1
  | [], _, _, _, _, h => by simp at h
  | q :: qs, l, hc, hd, p, h => by
    have hq : q.1 ≠ 123 := hc q (by simp)
    simp only [List.map_cons, List.nodup_cons,List.mem_map] at hd
    change p.2 ≤ (natL qs).lenBoundT ((natP q.1 123 q.2).lenBoundT l) p.1
    rcases List.mem_cons.mp h with rfl | hm
    · rw [lenBoundT_of_preserves (natL qs) p.1 (preserves_natL qs p.1 hq
        fun r hr he => hd.1 ⟨r,hr,he⟩)]
      exact natP_lower hq _ _
    · exact natL_lower qs _ (fun r hr => hc r (by simp [hr])) hd.2 p hm

/-- Tape 13 through tape 38 hold the immutable unary dimension templates. -/
private def entry (i : Fin 120) : ℕ :=
  match i.val with
  | 13 => 3 | 14 => 5 | 15 => 7 | 16 => 1 | 17 => 1 | 18 => 3 | 19 => 7
  | 20 => 3 | 21 => 3 | 22 => 2 | 23 => 9 | 24 => 9 | 25 => 7 | 26 => 7
  | 27 => 4 | 28 => 5 | 29 => 10 | 30 => 13 | 31 => 11 | 32 => 9 | 33 => 7
  | 34 => 10 | 35 => 10 | 36 => 18 | 37 => 1 | 38 => 9 | _ => 0

theorem row_count_eq (n N K k : ℕ) (hk : 2^K < 2^k) :
    rowCount (N := N) n hk = (n*8)*(2*(2*k)*(k*N)) := by
  change (Encode.Enum.list (α := Fin (n*8) × Fin 2 × Fresh.Col k × Fin k × Fin N)).length = _
  simp only [Encode.Enum.length_prod, AdvancedEncryption.RingBTVW.Algo.len_fin]
  ring

private theorem entry_lower (S n : ℕ) (hS : 0 < S) (l : Fin 124 → ℕ) (i : Fin 120) :
    let m := parameterIndex S n
    SigabaNeo.Tape.Prog.FirstRound.value n (entry i) ≤
      (natL (templates n (digit_capacity m) (config m (predicateBound S n)))).lenBoundT l (e120 i) := by
  dsimp only
  let m := parameterIndex S n
  let c := config m (predicateBound S n)
  let ls := templates n (digit_capacity m) c
  have dup : (ls.map Prod.fst).Nodup := by
    simp only [ls, templates, List.map_cons, List.map_nil]
    decide
  have ht := natL_lower ls l (templates_ne n (digit_capacity m) c) dup
  dsimp only [ls] at ht
  simp only [templates, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ht
  obtain ⟨-, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38⟩ := ht
  have trap (k : ℕ) : nTrap k = 1 + (2*k+2*k) := AdvancedEncryption.RingBTVW.Algo.len_trapCol
  have hw : c.d = columns m := rfl
  have sc := scale_pos m
  have hd : 1 < degree m := by
    rw [degree_eq]
    have h : 0 < scale m ^ 4 := pow_pos sc _
    omega
  have hK : 0 < modulusBits m := by rw [modulusBits_eq]; positivity
  have wide : 1 ≤ degree m * modulusBits m - modulusBits m := by
    have lt := Nat.mul_lt_mul_of_pos_right hd hK
    rw [Nat.one_mul] at lt
    omega
  have cast_i : e120 i = (Fin.ofNat 124 i.val) := by
    apply Fin.ext
    change i.val = i.val % 124
    exact (Nat.mod_eq_of_lt (by have := i.isLt; omega)).symm
  unfold entry
  split
  all_goals try exact Nat.zero_le _
  all_goals rename_i hi
  all_goals rw [cast_i,hi]
  all_goals first
    | apply le_trans _ h13
    | apply le_trans _ h14
    | apply le_trans _ h15
    | apply le_trans _ h16
    | apply le_trans _ h17
    | apply le_trans _ h18
    | apply le_trans _ h19
    | apply le_trans _ h20
    | apply le_trans _ h21
    | apply le_trans _ h22
    | apply le_trans _ h23
    | apply le_trans _ h24
    | apply le_trans _ h25
    | apply le_trans _ h26
    | apply le_trans _ h27
    | apply le_trans _ h28
    | apply le_trans _ h29
    | apply le_trans _ h30
    | apply le_trans _ h31
    | apply le_trans _ h32
    | apply le_trans _ h33
    | apply le_trans _ h34
    | apply le_trans _ h35
    | apply le_trans _ h36
    | apply le_trans _ h37
    | apply le_trans _ h38
  all_goals change n^_ ≤ _
  all_goals first
    | exact wide
    | have hscale : n ≤ scale m := scale_ge_layers S n hS
      obtain ⟨δ,hδ⟩ := Nat.exists_eq_add_of_le hscale
      simp only [trap, row_count_eq, hw,
        digits, Nat.add_sub_cancel_left, degree_eq, modulusBits_eq, columns_eq, hδ]
      ring_nf
      all_goals omega

private abbrev coreCode : ℕ := (SigabaNeo.Tape.Prog.FirstRound.analyzeAt 36 encCoreP entry).1

private theorem clock_floor (S n : ℕ) (hS : 0 < S) (hn : 1 ≤ n) :
    SigabaNeo.Tape.Prog.FirstRound.value n coreCode ≤ (machine S hS n).time := by
  let m := parameterIndex S n
  let c := config m (predicateBound S n)
  have tail (l : Fin 124 → ℕ) :
      SigabaNeo.Tape.Prog.FirstRound.value n coreCode ≤ (coreAndOutput n (digit_capacity m) c).timeBoundT l := by
    have h := (SigabaNeo.Tape.Prog.FirstRound.soundAt 36 hn encCoreP entry _ (entry_lower S n hS l)).1
    unfold coreAndOutput
    exact h.trans ((Nat.le_add_right ..).trans (Nat.le_add_left ..))
  unfold machine
  change _ ≤ _ + XProg.timeBoundT (program ..) _ + _
  apply le_trans _ ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  unfold program
  iterate 9 apply le_trans _ (Nat.le_add_left ..)
  exact tail _

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 100000 in
private theorem core_degree : 41 ≤ coreCode := by decide +kernel

theorem clock_lower (S n : ℕ) (hS : 0 < S) : n^40 ≤ (machine S hS n).time := by
  cases n with
  | zero => simp
  | succ n =>
    have hm : Monotone (SigabaNeo.Tape.Prog.FirstRound.value (n+1)) := by
      intro a b h
      cases a with
      | zero => exact Nat.zero_le _
      | succ a =>
        cases b with
        | zero => omega
        | succ b => exact Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_of_succ_le_succ h)
    exact (hm core_degree).trans (clock_floor S _ hS (Nat.succ_pos n))

theorem total_lower (S n : ℕ) (hS : 0 < S) (impl : Impl PE.sig)
    (usesEnc : impl.machine .enc = machine S hS n) :
    n^41 ≤ PE.cost (PE.BranchingProgram.linearUseParams n) impl := by
  have h := clock_lower S n hS
  rw [← usesEnc] at h
  rw [show 41 = 40+1 by decide, pow_succ, Nat.mul_comm]
  apply (Nat.mul_le_mul_left n (h.trans (Nat.le_add_right ..))).trans
  exact (Nat.le_add_left ..).trans (Nat.le_add_right ..)

end AdvancedEncryption.RingBTVW.LayerProgram.Encryption
