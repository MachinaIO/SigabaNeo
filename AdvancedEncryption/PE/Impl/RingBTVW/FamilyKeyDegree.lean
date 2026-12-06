import PE.Impl.RingBTVW.FamilyKeyPhaseDegree

/-! Public KeyGen clock and transition-table cost from the charge on the stream inputs. -/
namespace AdvancedEncryption.RingBTVW.Family.KeyCost
open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Lattices
open AdvancedEncryption.RingBTVW.Prog BlockParams SigabaNeo.Lattices.Algo
open AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram SigabaNeo.Tape.Prog
set_option maxRecDepth 12000
set_option maxHeartbeats 600000
attribute [local irreducible] PolyCost in
theorem key_clock_of_stream {d} (hd : 52 ≤ d) (hsr : StreamCharge d) : PolyCost (fun n => ((machines n).key).time) d := by
  let a n := 8*(nKG (cap n) (cfg n)+2)
  have hi := key_input_degree
  have ha : PolyCost a 22 := by dsimp only [a]; key_degree_bound
  have hf : PolyCost (fun n => frontBTn bpLen bpLen (a n)) 44 := by
    let x n := bpLen + (a n + 1) + 2^64
    have hx : PolyCost x 22 := by unfold x; key_degree_bound
    exact (((PolyCost.const (2^8)).mul (hx.pow 2)).mono fun n =>
      frontBTn_le (by decide) bpLen_le (by dsimp [x]; omega) (by dsimp [x]; omega) (by dsimp [x]; omega))
  obtain ⟨t,g,ht,hg,h⟩ := block_charge hd hsr (fun n => max (a n) (frontBA bpLen)) (by simpa only [Nat.max_zero] using ha.max (PolyCost.const _))
  let s n := max (modulusBits n) (max (g n) (tmplMax (keyTmplR (cap n) (cfg n) (keyCfg n))))
  have hs : PolyCost s 22 := PolyCost.max (f := modulusBits) widthUpper
    (PolyCost.max (f := g) (g := fun n => tmplMax (keyTmplR (cap n) (cfg n) (keyCfg n))) hg templateUpper)
  have hwin := windowTail_degree (g := s) hs
  have hdummy := dummyDegree
  have ge n : s n ≤ winTop (cap n) (cfg n) (s n) := by unfold winTop; omega
  have bound n := ph_keyGenF_v (hk := cap n) (c := cfg n) frEmb_eF (by decide) (frontSpec_frontBP bpLen).ph
    (bfX (cap n) (cfg n) (stream n)) 512 (keyCfg n) (Tb := t n) (Gb := s n)
    (fun l _ _ hl l' hl' => ⟨(h n l' (hl'.trans hl)).1,fun i => ((h n l' (hl'.trans hl)).2 i).trans
      (by unfold v02; split <;> first | exact (le_max_left ..).trans (le_max_right ..) | exact le_rfl)⟩)
    (smallWidth n).le (highWidth n).le ((le_max_left ..).trans (ge n))
    (fun x hx => (le_tmplMax _ x hx).trans ((le_max_right ..).trans ((le_max_right ..).trans (ge n))))
  apply PolyCost.mono (g := fun n => 2*(nKG (cap n) (cfg n)+1)+2+
    keyGTFv (cap n) (cfg n) (frontBTn bpLen bpLen (a n)) (frontBA bpLen) (keyCfg n) (t n) (s n) +
    (2* keyBLFv (cap n) (cfg n) (frontBA bpLen) (keyCfg n) (s n) + 2))
  · simp only [keyGTFv, keyBTFv, keyBLFv, parseT, dumT, dumD, longT, putT, leT, unfrT, prefT, frT,
      winTop, smallWidth, highWidth]
    have hr := ringUpper
    have hk := digitsUpper
    have hK := widthUpper
    have hc := columnsUpper
    have pk : PolyCost (fun n => lenPK (cap n) (cfg n)) 16 := by key_layout_degree
    apply PolyCost.weaken
    · key_degree_tree
    · simp only [Nat.zero_add, Nat.add_zero, max_le_iff]
      repeat' apply And.intro
      all_goals first | exact le_rfl | exact le_trans (b := 52) (by decide) hd
  · intro n
    change (keyMachineP _ _ _ _).time ≤ _
    rw [time_keyMachineP]
    exact Nat.add_le_add (Nat.add_le_add_left (bound n).1 _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (bound n).2) _)

private theorem block_states_degree : PolyCost (fun n => (bfX (cap n) (cfg n) (stream n)).size) 22 := by

  apply PolyCost.mono _ (fun n => size_bfX_le (hk := cap n) (c := cfg n) (stream n)
    (X := keyBudget n 0) (m := keyBudget n 0) (by unfold keyBudget; omega) (by unfold keyBudget; omega)
    (by unfold keyBudget; omega)
    (by unfold keyBudget; omega)
    (by unfold keyBudget; omega)
    (by unfold keyBudget; omega)

    (fun x hx => lt_of_le_of_lt ((le_tmplMax _ x hx).trans (by unfold keyBudget; omega)) Nat.lt_two_pow_self)
    (fun x hx => lt_of_le_of_lt ((le_tmplMax _ x hx).trans (by unfold keyBudget; omega)) Nat.lt_two_pow_self))
  have hb := budget_degree ((PolyCost.const 0).weaken (show 0 ≤ 22 by decide))
  have hs := stream_size_degree
  key_degree_bound

private theorem key_program_degree : PolyCost (fun n => (keyGenP (cap n) (cfg n)
    (bfX (cap n) (cfg n) (stream n)) (keyCfg n)).size) 22 := by
  have hf : PolyCost (fun n => (frontBP (cfg n).L).size) 0 := PolyCost.const (frontBP bpLen).size
  have hi := key_input_degree
  have hb := block_states_degree
  have ht := templateUpper
  have hd := dummyDegree
  apply PolyCost.mono _ (fun n => size_keyGenF (hk := cap n) (c := cfg n) eF (frontBP (cfg n).L)
    (bfX (cap n) (cfg n) (stream n)) 512 (keyCfg n) _ (fun x hx => (le_tmplMax _ x hx).trans_lt Nat.lt_two_pow_self))
  simp only [smallWidth, highWidth]
  key_layout_degree

theorem key_states_degree : PolyCost (fun n => ((machines n).key).states) 22 := by
  change PolyCost (fun n => ((keyGenP (cap n) (cfg n) (bfX (cap n) (cfg n) (stream n))
    (keyCfg n)).toMachineB 255 0 (nKG (cap n) (cfg n))).states) 22
  simp only [XProg.states_toMachineB, XProg.card_state]
  have ht := key_program_degree
  have hi := key_input_degree
  key_degree_bound

attribute [local irreducible] PolyCost in
theorem public_key_of_stream {d} (hd : 52 ≤ d) (hsr : StreamCharge d) :
    PolyCost (fun n => ((publicImplementation n).machine .keyGen).cost) d := by
  have internal := Machine.polyCost (M := fun n => (machines n).key) (k := 256) (a := d) (b := 22)
    (fun _ => rfl) (key_clock_of_stream hd hsr) key_states_degree
  have header : PolyCost (fun n => (PublicHeader.header PUniv (familyParams n)).length) 1 := by
    change PolyCost (fun n => (Turing.MultiTapeTM.frame (paramsWord PUniv (familyParams n))).length) 1
    simp only [Turing.MultiTapeTM.length_frame, Generic.length_familyParamsWord_bp]
    exact ((PolyCost.const 2).mul (((PolyCost.const 4).mul PolyCost.index).add (PolyCost.const 3))).add (PolyCost.const 1)
  apply PolyCost.weaken (Machine.polyCost_linearHeader (a := max d (22+22)) (M := fun n => (implementation n).machine .keyGen)
    (k := 256) (fun _ => rfl) (PublicHeader.header PUniv params) header internal)
  omega

theorem key_clock_degree : PolyCost (fun n => ((machines n).key).time) 352 :=
  key_clock_of_stream (by decide) (streamCharge_of_runAt stream_degree)

theorem public_key_degree : PolyCost (fun n => ((publicImplementation n).machine .keyGen).cost) 352 :=
  public_key_of_stream (by decide) (streamCharge_of_runAt stream_degree)

end AdvancedEncryption.RingBTVW.Family.KeyCost
