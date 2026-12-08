import PE.RingBTVW.LayerCipherTemplateCost
import PE.RingBTVW.LayerDecryptionCost
import SigabaNeoStd.Machines.Pack.MapBound
import SigabaNeoStd.Machines.Prog.StraightSize

namespace AdvancedEncryption.RingBTVW.LayerProgram

open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo Fresh Family

namespace BggLoaderCost

private abbrev m (S n : ℕ) := parameterIndex S n
private abbrev N (S n : ℕ) := degree (m S n)
private abbrev K (S n : ℕ) := modulusBits (m S n)
private abbrev digitsAt (S n : ℕ) := digits (m S n)

private def zipProgram (S n : ℕ) := zipCipherRows (N S n) (K S n) (digitsAt S n)
  (Enum.list (α := Input n × BI (N S n) (digitsAt S n))).length

private theorem row_count (n N k : ℕ) :
    (Enum.list (α := Input n × BI N k)).length = (n*8)*(2*((2*k)*(k*N))) := by
  change (Enum.list (α := Fin (n*8) × Fin 2 × Fresh.Col k × Fin k × Fin N)).length = _
  simp only [Enum.length_prod,RingBTVW.Algo.len_fin]

theorem zip_count_degree (S : ℕ) : PolyCost (fun n => (zipProgram S n).pcount) 17 := by
  simp only [zipProgram,(zipCipherRows_count ..).2,row_count,lenA]
  have idx : PolyCost (fun n : ℕ => n) 1 := PolyCost.index
  have hn := ring_upper S
  have hk := width_upper S
  have hd := digits_upper S
  apply PolyCost.weaken
  · with_reducible repeat' first | exact idx | assumption | exact PolyCost.const _ | apply PolyCost.mul | apply PolyCost.add
  · decide

/-- Relabelling the row zipper into the full machine charges every sweep at the
ambient tape length. The instruction count bounds the additional tape growth. -/
theorem zip_bounds {k} (u : Fin 256 → Fin k) (S n M : ℕ) :
    let p := zipProgram S n
    UBP (Tape.Prog.map u p) M (p.pcount*(2*(M+p.pcount)+5)) (M+p.pcount) := by
  intro p
  have hf : p.LoopFree := (zipCipherRows_count ..).1
  apply (ubp_global _ _).mono
  · rw [timeBound_map]; exact timeBound_le_pcount p hf M
  · rw [lenBound_map]; exact lenBound_le_pcount p hf M

private def bitLayout : Asg := [pTop,pTop,[([0,1],1)],[([0,0,1],1)],[([0,1,1],1)],
  [([0,0,0,1],1)],[([0,0,0,0,1],1)]]

private def bitSummary := (absRun 12 coefBitsP bitLayout).getD ([],[])

private theorem bit_checked : absRun 12 coefBitsP bitLayout = some bitSummary := by decide +kernel

/-- The coefficient extraction loop performs degree-eleven many sweeps when
the ring dimension has degree four and the modulus width has degree two. -/
private theorem bit_sweeps_degree : pDegree [17,2,4,3,6] bitSummary.2 ≤ 11 := by decide +kernel

private abbrev entries (n k : ℕ) := (n*8)*(2*(2*k))
private def templateWidth (N K k n : ℕ) :=
  entries n k*(k*N)+K+N+N*K+entries n k+(k-K)*N

private abbrev templateTapes := (List.finRange 13).filter (· != 1)
private abbrev bitInit (N K k n : ℕ) := setTapes (bitTemplates N K k n) templateTapes

private theorem template_bound (N K k n : ℕ) (i : Fin 13) :
    (bitTemplates N K k n i).length ≤ templateWidth N K k n := by
  fin_cases i <;> simp [bitTemplates,templateWidth,entries] <;> omega

private def setupCount (N K k n : ℕ) := 13*(templateWidth N K k n + 1)+1

private theorem setup_count (N K k n : ℕ) : (bitInit N K k n).pcount ≤ setupCount N K k n := by
  have h := setTapes_count _ _ (template_bound N K k n) templateTapes
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide : templateTapes.length ≤ 13)) _)

private def bitEnv (M N K k n : ℕ) := [M,K,N,entries n k,(k-K)*N]

set_option maxHeartbeats 800000 in
private theorem coef_clock {j : ℕ} (u : Fin 13 ↪ Fin j) (N K k n M : ℕ)
    (l : Fin j → ℕ) (hl : ∀ i, l i ≤ M) :
    let C := setupCount N K k n
    let A := M+C
    let cost := pEval (bitEnv A N K k n) bitSummary.2
    (map u (cipherBitsProgram N K k n)).timeBoundT l ≤ C*(2*A+5)+(2*A+3)*cost ∧
      ∀ i, (map u (cipherBitsProgram N K k n)).lenBoundT l i ≤ A := by
  intro C A cost
  let p := bitInit N K k n
  let l' := (map u p).lenBoundT l
  have init : UBP (map u p) M (p.pcount*(2*(M+p.pcount)+5)) (M+p.pcount) := (ubp_global (map u p) M).mono
    (by rw [timeBound_map]; exact timeBound_le_pcount _ (setTapes_loopFree ..) M)
    (by rw [lenBound_map]; exact lenBound_le_pcount _ (setTapes_loopFree ..) M)
  have count : p.pcount ≤ C := setup_count N K k n
  have hm (i) : l' i ≤ A := ((init l hl).2 i).trans (Nat.add_le_add_left count M)
  have assignment : ∀ i, l' (u i) ≤ bnd (bitEnv A N K k n) bitLayout i := by
    intro i
    by_cases output : i = 0 ∨ i = 1
    · rcases output with eq | eq <;> subst i <;> exact (hm _).trans_eq (by simp [bitLayout,bitEnv,bnd,aGet,pTop,pEval,mEval])
    · change (map u p).lenBoundT l (u i) ≤ _
      rw [lenBoundT_map_apply]
      change (setTapes _ _).lenBoundT _ i ≤ _
      rw [setTapes_lengths]
      fin_cases i <;> simp_all [templateTapes,bitTemplates,bitEnv,bnd,bitLayout,aGet,pEval,mEval,entries,Nat.mul_comm]
  have sound := (absRun_sound 12 coefBitsP bit_checked) (bitEnv A N K k n) j u u.injective l' assignment hm
  constructor
  · change (map u p).timeBoundT l + (map u coefBitsP).timeBoundT l' ≤ _
    exact Nat.add_le_add ((init l hl).1.trans (Nat.mul_le_mul count (by dsimp [A]; omega))) sound.2
  · change ∀ i, (map u coefBitsP).lenBoundT l' i ≤ A
    exact lenBoundT_le_const _ (noGrow_coefBitsP.map u) hm

private theorem bit_setup_degree (S : ℕ) :
    PolyCost (fun n => setupCount (N S n) (K S n) (digitsAt S n) n) 9 := by
  have idx : PolyCost (fun n : ℕ => n) 1 := PolyCost.index
  have hn := ring_upper S
  have hk := width_upper S
  have hd := digits_upper S
  unfold setupCount templateWidth entries
  apply PolyCost.weaken
  · with_reducible repeat' first | exact idx | assumption | exact PolyCost.const _ | apply PolyCost.mul | apply PolyCost.add | apply PolyCost.sub
  · decide

theorem bit_initialization_count (S : ℕ) :
    PolyCost (fun n => (bitInit (N S n) (K S n) (digitsAt S n) n).pcount) 9 :=
  (bit_setup_degree S).mono fun _ => setup_count ..

/-- Coefficient extraction from serialized GSW ciphertexts at the degree-17 ambient bound. -/
theorem coefficient_bounds {j} (u : Fin 13 ↪ Fin j) (S : ℕ) (l : ℕ → Fin j → ℕ)
    (space : PolyCost (fun n => supB (l n)) 17) :
    let p := fun n => map u (cipherBitsProgram (N S n) (K S n) (digitsAt S n) n)
    PolyCost (fun n => (p n).timeBoundT (l n)) 28 ∧
      PolyCost (fun n => supB ((p n).lenBoundT (l n))) 17 := by
  intro p
  let M n := supB (l n)
  have count := bit_setup_degree S
  have ambient := space.add count
  have bounds n := coef_clock u (N S n) (K S n) (digitsAt S n) n (M n) (l n) (le_supB _)
  have idx : PolyCost (fun n : ℕ => n) 1 := PolyCost.index
  have en := (idx.mul (PolyCost.const 8)).mul ((PolyCost.const 2).mul ((PolyCost.const 2).mul (digits_upper S)))
  have pad := ((digits_upper S).sub (K S)).mul (ring_upper S)
  have vars : Degrees (fun n => bitEnv (M n + setupCount (N S n) (K S n) (digitsAt S n) n)
      (N S n) (K S n) (digitsAt S n) n) [17,2,4,3,6] :=
    .cons ambient (.cons (width_upper S) (.cons (ring_upper S) (.cons en (.cons pad .nil))))
  have sweeps := (vars.polyCost bitSummary.2).weaken bit_sweeps_degree
  exact ⟨((count.mul (((PolyCost.const 2).mul ambient).add (PolyCost.const 5))).add
      ((((PolyCost.const 2).mul ambient).add (PolyCost.const 3)).mul sweeps)).mono (fun n => (bounds n).1),
    ambient.mono (fun n => Finset.sup_le fun i _ => (bounds n).2 i)⟩

theorem tails_count {j} (i : Fin j) (a : ℕ) :
    (tailsP i a).LoopFree ∧ (tailsP i a).pcount = a+1 := by
  induction a with
  | zero => exact ⟨trivial,rfl⟩
  | succ a ih =>
    exact ⟨⟨trivial,ih.1⟩,by simp [tailsP,pcount,ih.2,Nat.add_comm]⟩

private abbrev cursorSuffix (N K k n d : ℕ) :=
  (cp ValVM.tX2 (0 : Fin 256)).seq ((tailsP ValVM.tX0 (arrayOffset N K k d)).seq
    (tailsP ValVM.tX1 (psiWidth N K k n + arrayOffset N K k d)))

private theorem suffix_count (N K k n d : ℕ) :
    (cursorSuffix N K k n d).LoopFree ∧ (cursorSuffix N K k n d).pcount =
      3 + 2*arrayOffset N K k d + psiWidth N K k n := by
  refine ⟨⟨trivial,(tails_count ..).1,(tails_count ..).1⟩,?_⟩
  simp only [pcount,(tails_count ..).2]; omega

private theorem cursor_count_degree (S : ℕ) :
    PolyCost (fun n => (cursorSuffix (N S n) (K S n) (digitsAt S n) n (columns (m S n))).pcount) 12 := by
  have off (N K k d : ℕ) : arrayOffset N K k d = d*(N*K)+(1+(2*k+2*k))*(N*K) := by
    change (Enum.list (α := Fin 1)).length * ((Enum.list (α := Fin d)).length * _) +
      (Enum.list (α := Fin 1)).length * ((Enum.list (α := TrapCol k)).length * _) = _
    simp only [RingBTVW.Algo.len_fin,RingBTVW.Prog.len_trap,one_mul]
  have psi (n N K k : ℕ) : psiWidth N K k n = (n*8)*(2*((2*k)*(N*K))) := by
    change (Enum.list (α := Fin (n*8))).length * ((Enum.list (α := Fin 2)).length *
      ((Enum.list (α := Fresh.Col k)).length * (N*K))) = _
    simp only [Enum.length_prod,RingBTVW.Algo.len_fin]
  simp only [(suffix_count ..).2,off,psi]
  have idx : PolyCost (fun n : ℕ => n) 1 := PolyCost.index
  have hn := ring_upper S
  have hk := width_upper S
  have hd := digits_upper S
  have hc := columns_upper S
  apply PolyCost.weaken
  · with_reducible repeat' first | exact idx | assumption | exact PolyCost.const _ | apply PolyCost.mul | apply PolyCost.add
  · decide

theorem mapped_straight_cost {j k} (u : Fin j → Fin k) (p : ℕ → Tape.Prog j)
    (l : ℕ → Fin k → ℕ) {a b} (hf : ∀ n, (p n).LoopFree)
    (hc : PolyCost (fun n => (p n).pcount) a) (hm : PolyCost (fun n => supB (l n)) b) :
    PolyCost (fun n => (map u (p n)).timeBoundT (l n)) (a+max b a) ∧
      PolyCost (fun n => supB ((map u (p n)).lenBoundT (l n))) (max b a) := by
  have bound n : UBP (map u (p n)) (supB (l n))
      ((p n).pcount*(2*(supB (l n)+(p n).pcount)+5)) (supB (l n)+(p n).pcount) := by
    apply (ubp_global _ _).mono
    · rw [timeBound_map]; exact timeBound_le_pcount _ (hf n) _
    · rw [lenBound_map]; exact lenBound_le_pcount _ (hf n) _
  have h n := bound n (l n) (le_supB _)
  refine ⟨?_, (hm.add hc).mono (fun n => Finset.sup_le fun i _ => (h n).2 i)⟩
  simpa using (hc.mul (((PolyCost.const 2).mul (hm.add hc)).add (PolyCost.const 5))).mono (fun n => (h n).1)

private theorem seq_bounds {j a b c d : ℕ} (p q : ℕ → Tape.Prog j) (l : ℕ → Fin j → ℕ)
    (hp : PolyCost (fun n => (p n).timeBoundT (l n)) a)
    (hq : PolyCost (fun n => (q n).timeBoundT ((p n).lenBoundT (l n))) b ∧
      PolyCost (fun n => supB ((q n).lenBoundT ((p n).lenBoundT (l n)))) c)
    (h : max a b ≤ d) :
    PolyCost (fun n => ((p n).seq (q n)).timeBoundT (l n)) d ∧
      PolyCost (fun n => supB (((p n).seq (q n)).lenBoundT (l n))) c :=
  ⟨(hp.add hq.1).weaken h,hq.2⟩

private theorem open_map {j} (u : Fin 256 ↪ Fin j) (N K k n d : ℕ) :
    map u (openCipherRows N K k n d) = (map u (cp 1 ValVM.tX1)).seq
      ((map (bitPorts.trans u) (cipherBitsProgram N K k n)).seq (map u (cursorSuffix N K k n d))) := by
  unfold openCipherRows
  simp only [map]
  rw [map_map]
  rfl

/-- Cursor initialization includes coefficient extraction and both serialized row offsets. -/
theorem open_rows_bounds {j} (u : Fin 256 ↪ Fin j) (S : ℕ) (l : ℕ → Fin j → ℕ)
    (space : PolyCost (fun n => supB (l n)) 17) :
    PolyCost (fun n => (map u (openCipherRows (N S n) (K S n) (digitsAt S n) n (columns (m S n)))).timeBoundT (l n)) 29 ∧
    PolyCost (fun n => supB ((map u (openCipherRows (N S n) (K S n) (digitsAt S n) n (columns (m S n)))).lenBoundT (l n))) 17 := by
  let cpProg := fun _ : ℕ => cp (1 : Fin 256) ValVM.tX1
  let first := fun n => map u (cpProg n)
  let l₁ := fun n => (first n).lenBoundT (l n)
  let coeff := fun n => map (bitPorts.trans u) (cipherBitsProgram (N S n) (K S n) (digitsAt S n) n)
  let l₂ := fun n => (coeff n).lenBoundT (l₁ n)
  let last := fun n => cursorSuffix (N S n) (K S n) (digitsAt S n) n (columns (m S n))
  have cpBound := mapped_straight_cost u cpProg l (fun _ => trivial) (PolyCost.const 1) space
  have bits := coefficient_bounds (bitPorts.trans u) S l₁ cpBound.2
  have suffix := mapped_straight_cost u last l₂ (fun n => (suffix_count (N S n) (K S n) (digitsAt S n) n (columns (m S n))).1) (cursor_count_degree S) bits.2
  have rest := seq_bounds coeff (fun n => map u (last n)) l₁ bits.1 suffix (d := 29) (by decide)
  simp only [open_map]
  exact seq_bounds first _ l cpBound.1 rest (by decide)

private def physicalPorts : Fin 256 ↪ Fin 796 where
  toFun := DecLayout.bggPort
  inj' := by
    intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    simpa [DecLayout.bggPort] using this

/-- Cursor initialization at the actual Dec entry after distributing the four parsed fields. -/
theorem decryption_cursor_bounds (S : ℕ) (hS : 0 < S) :
    let p := fun n => map DecLayout.bggPort (openCipherRows (N S n) (K S n) (digitsAt S n) n (columns (m S n)))
    let l := Decryption.circuitEntry S hS
    PolyCost (fun n => (p n).timeBoundT (l n)) 29 ∧
      PolyCost (fun n => supB ((p n).lenBoundT (l n))) 17 :=
  open_rows_bounds physicalPorts S _ (Decryption.circuit_entry_space S hS)

private def initialBundle (S n : ℕ) : Tape.Prog 256 :=
  putW (ValVM.tWd ValVM.GST) (bggConstant (N S n) (K S n) (digitsAt S n))

private theorem bundle_count (S : ℕ) : PolyCost (fun n => (initialBundle S n).pcount) 16 := by
  have size (N K : ℕ) : (bggConstant N K (K+1)).length =
      (2*((2*(K+1))*((K+1)*N)))*(lenA N K (K+1) 1+lenA N K (K+1) 1+N*K) := by
    rw [bggConstant_length]; simp only [Enum.length_prod,RingBTVW.Algo.len_fin]
  simp only [initialBundle,pcount_putW, digitsAt,digits,size,lenA]
  have hn := ring_upper S
  have hk := width_upper S
  apply PolyCost.weaken
  · with_reducible repeat' first | assumption | exact PolyCost.const _ | apply PolyCost.mul | apply PolyCost.add
  · decide

/-- The Dec prefix consuming the serialized rows of both keys and ciphertexts. -/
def rowPrefix (S n : ℕ) : Tape.Prog 796 :=
  (map DecLayout.bggPort (openCipherRows (N S n) (K S n) (digitsAt S n) n (columns (m S n)))).seq
    ((map DecLayout.bggPort (initialBundle S n)).seq (map DecLayout.bggPort (zipProgram S n)))

theorem row_prefix_bounds (S : ℕ) (hS : 0 < S) :
    let l := Decryption.circuitEntry S hS
    PolyCost (fun n => (rowPrefix S n).timeBoundT (l n)) 34 ∧
      PolyCost (fun n => supB ((rowPrefix S n).lenBoundT (l n))) 17 := by
  intro l
  let first := fun n => map DecLayout.bggPort (openCipherRows (N S n) (K S n) (digitsAt S n) n (columns (m S n)))
  let mid := fun n => map DecLayout.bggPort (initialBundle S n)
  let last := fun n => map DecLayout.bggPort (zipProgram S n)
  let l₁ := fun n => (first n).lenBoundT (l n)
  let l₂ := fun n => (mid n).lenBoundT (l₁ n)
  have hf := decryption_cursor_bounds S hS
  have hm := mapped_straight_cost DecLayout.bggPort (initialBundle S) l₁
    (fun n => loopFree_putW ..) (bundle_count S) hf.2
  have hz := mapped_straight_cost DecLayout.bggPort (zipProgram S) l₂
    (fun n => (zipCipherRows_count ..).1) (zip_count_degree S) hm.2
  have rest := seq_bounds mid last l₁ hm.1 hz (d := 34) (by decide)
  exact seq_bounds first (fun n => (mid n).seq (last n)) l hf.1 rest (by decide)

/-- From the framed Dec input through the last ciphertext row consumed by the BGG loader. -/
noncomputable def rowsClock (S : ℕ) (hS : 0 < S) (n : ℕ) :=
  Decryption.frontClock S hS n + (Decryption.distributionClock S hS n +
    (rowPrefix S n).timeBoundT (Decryption.circuitEntry S hS n))

theorem rows_clock_tight (S : ℕ) (hS : 0 < S) :
    TightCost (rowsClock S hS) (.polynomial 34 (by decide)) := by
  have upper := (Decryption.front_upper S hS).add ((Decryption.distribution_clock_upper S hS).add
    (row_prefix_bounds S hS).1)
  apply TightCost.of_polynomial _ (upper.costLe (by decide)) 1
  apply Filter.Eventually.of_forall
  intro n
  have lower : n^34 ≤ rowsClock S hS n :=
    (Decryption.front_clock_lower S n hS).trans (Nat.le_add_right ..)
  rw [one_mul]
  convert (show (n : ℝ)^34 ≤ (rowsClock S hS n : ℝ) from by exact_mod_cast lower) using 1
  all_goals first | rfl | norm_num

private theorem prefix_time_le {j : ℕ} (a b c d : Tape.Prog j) (l : Fin j → ℕ) :
    (a.seq (b.seq c)).timeBoundT l ≤ (a.seq (b.seq (c.seq d))).timeBoundT l :=
  Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_right ..) _) _

theorem rows_clock_le_machine (S n : ℕ) (hS : 0 < S) :
    rowsClock S hS n ≤ (Decryption.machine S n hS).time := by
  let l := Decryption.circuitEntry S hS n
  let loader := bggLoader S n (N S n) (K S n) (columns (m S n))
  have loads : (rowPrefix S n).timeBoundT l ≤ (map DecLayout.bggPort loader).timeBoundT l :=
    prefix_time_le _ _ _ _ _
  let m := parameterIndex S n
  let c := config m (predicateBound S n)
  have dec := DecLayout.bgg_clock_le S n (N S n) (K S n) (columns m)
    (RingBTVW.Prog.decFinB (digit_capacity m) c n).flat l
  have middle := Nat.add_le_add_left (Nat.add_le_add_left (loads.trans dec) (Decryption.distributionClock S hS n))
    (Decryption.frontClock S hS n)
  exact (middle.trans (Nat.le_add_left ..)).trans (Nat.le_add_right ..)

private abbrev padWord (S n : ℕ) := (List.replicate (operandWidth S n-n*8)
  (bggConstant (N S n) (K S n) (digitsAt S n))).flatten

private abbrev staticPorts := (List.finRange 256).filter (fun i => i != ValVM.tWd ValVM.GS && i != ValVM.tWd ValVM.GST)

private def install (S n : ℕ) : Tape.Prog 256 :=
  (emitBits (ValVM.tWd ValVM.GST) (padWord S n)).seq ((tl (ValVM.tWd ValVM.GS)).seq
    (setTapes (bggTemplate S n (N S n) (K S n)) staticPorts))

private theorem install_free (S n : ℕ) : (install S n).LoopFree :=
  ⟨(emitBits_count ..).1,trivial,setTapes_loopFree ..⟩

private theorem install_count (S : ℕ) : PolyCost (fun n => (install S n).pcount) 17 := by
  obtain ⟨L,hL,fits⟩ := template_size_upper S
  have static := ((PolyCost.const staticPorts.length).mul (hL.add (PolyCost.const 1))).add (PolyCost.const 1)
  have setCount := static.mono (fun n => setTapes_count _ (L n) (fits n) staticPorts)
  have bundle := (bundle_count S).mono (fun n =>
    show (bggConstant (N S n) (K S n) (digitsAt S n)).length ≤ (initialBundle S n).pcount by
      rw [initialBundle,pcount_putW]; omega)
  have width : PolyCost (operandWidth S) 1 := by
    unfold operandWidth
    exact ((((PolyCost.index.mul (PolyCost.const 8)).add (PolyCost.const 1))).add
      ((PolyCost.const 3).add (PolyCost.index.mul (PolyCost.const (S*1020)))))
  have pad := ((width.sub (fun n => n*8)).mul bundle).add (PolyCost.const 1)
  have total := pad.add ((PolyCost.const 1).add setCount)
  apply total.mono
  intro n
  change (emitBits _ _).pcount + (1 + (setTapes _ staticPorts).pcount) ≤ _
  rw [(emitBits_count ..).2]
  simp only [padWord,List.length_flatten,List.map_replicate,List.sum_replicate,nsmul_eq_mul,Nat.cast_id]
  exact le_rfl

private theorem reassociate_clock {j} (a b c d : Tape.Prog j) (l : Fin j → ℕ) :
    (a.seq (b.seq (c.seq d))).timeBoundT l = ((a.seq (b.seq c)).seq d).timeBoundT l := by
  simp only [timeBoundT_seq,Nat.add_assoc]
  rfl

private theorem append_bounds {j a b c : ℕ} (p q r t : ℕ → Tape.Prog j) (l : ℕ → Fin j → ℕ)
    (hp : PolyCost (fun n => ((p n).seq ((q n).seq (r n))).timeBoundT (l n)) a)
    (ht : let after := fun n => ((p n).seq ((q n).seq (r n))).lenBoundT (l n)
      PolyCost (fun n => (t n).timeBoundT (after n)) b ∧
        PolyCost (fun n => supB ((t n).lenBoundT (after n))) c) :
    let full := fun n => (p n).seq ((q n).seq ((r n).seq (t n)))
    PolyCost (fun n => (full n).timeBoundT (l n)) (max a b) ∧
      PolyCost (fun n => supB ((full n).lenBoundT (l n))) c := by
  refine ⟨(hp.add ht.1).mono (fun n => ?_),ht.2⟩
  exact (reassociate_clock _ _ _ _ _).le

/-- Complete BGG loader on the tape bounds delivered by the Dec parser and distributor. -/
theorem loader_bounds (S : ℕ) (hS : 0 < S) :
    let loader := fun n => map DecLayout.bggPort (bggLoader S n (N S n) (K S n) (columns (m S n)))
    let l := Decryption.circuitEntry S hS
    PolyCost (fun n => (loader n).timeBoundT (l n)) 34 ∧
      PolyCost (fun n => supB ((loader n).lenBoundT (l n))) 17 := by
  let l := Decryption.circuitEntry S hS
  let l' := fun n => (rowPrefix S n).lenBoundT (l n)
  have rows := row_prefix_bounds S hS
  have tail := mapped_straight_cost DecLayout.bggPort (install S) l' (install_free S) (install_count S) rows.2
  have bound := append_bounds
    (fun n => map DecLayout.bggPort (openCipherRows (N S n) (K S n) (digitsAt S n) n (columns (m S n))))
    (fun n => map DecLayout.bggPort (initialBundle S n))
    (fun n => map DecLayout.bggPort (zipProgram S n))
    (fun n => map DecLayout.bggPort (install S n)) l rows.1 tail
  exact bound

private theorem gsw_free (S n N K : ℕ) : (gswLoader S n N K).LoopFree :=
  ⟨loopFree_putW ..,(loadEntries_count ..).1,(emitBits_count ..).1,trivial,setTapes_loopFree ..⟩

private theorem gsw_count (S : ℕ) : PolyCost (fun n => (gswLoader S n (N S n) (K S n)).pcount) 16 := by
  obtain ⟨L,hL,fits⟩ := gsw_template_upper S
  have count := (((PolyCost.const staticPorts.length).mul (hL.add (PolyCost.const 1))).add
    (PolyCost.const 1)).mono (fun n => setTapes_count _ (L n) (fits n) staticPorts)
  have suffix (N K k : ℕ) : (gswSuffix N K k).length = lenA N K k 1 + N*K := by
    simp [gswSuffix,colsW,length_matW,lenA,FixedEnc.length]
  have hn := ring_upper S
  have hk := width_upper S
  have idx : PolyCost (fun n : ℕ => n) 1 := PolyCost.index
  simp only [gswLoader,pcount,pcount_putW,(loadEntries_count ..).2,(emitBits_count ..).2,
    List.length_flatten,List.map_replicate,List.sum_replicate,nsmul_eq_mul,Nat.cast_id,
    gswConstant_length,suffix,tl,lenA,operandWidth]
  apply PolyCost.weaken
  · with_reducible repeat' first | exact count | exact idx | assumption | exact PolyCost.const _ | apply PolyCost.mul | apply PolyCost.add | apply PolyCost.sub
  · decide

noncomputable abbrev familyLoaders (S n : ℕ) := DecLayout.loaders S n (N S n) (K S n) (columns (m S n))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
attribute [local irreducible] PolyCost in
/-- State count of the two compiled decryption loaders, including both branch bodies
of the zipper and the fixed code for coefficient extraction. -/
theorem loader_size (S : ℕ) : PolyCost (fun n => (familyLoaders S n).size) 17 := by
  let init := fun n => bitInit (N S n) (K S n) (digitsAt S n) n
  have initSize := polySize_of_pcount init (fun n => setTapes_loopFree ..)
    ((bit_setup_degree S).mono (fun n => setup_count ..))
  have cursor := polySize_of_pcount _ (fun n => (suffix_count (N S n) (K S n) (digitsAt S n) n (columns (m S n))).1)
    (cursor_count_degree S)
  have openSize := (PolyCost.const ((cp (1 : Fin 256) ValVM.tX1).size)).add
    ((initSize.add (PolyCost.const coefBitsP.size)).add cursor)
  have bundle := polySize_of_pcount _ (fun _ => loopFree_putW ..) (bundle_count S)
  have zip := polySize_of_pcount (zipProgram S) (fun _ => (zipCipherRows_count ..).1) (zip_count_degree S)
  have tail := polySize_of_pcount _ (install_free S) (install_count S)
  have gsw := polySize_of_pcount _ (fun n => gsw_free S n _ _) (gsw_count S)
  simp only [familyLoaders,DecLayout.loaders,Tape.Prog.size_seq,size_map,bggLoader,openCipherRows,cipherBitsProgram]
  exact (openSize.add (bundle.add (zip.add tail))).add gsw

theorem both_loader_bounds (S : ℕ) (hS : 0 < S) :
    let l := Decryption.circuitEntry S hS
    PolyCost (fun n => (familyLoaders S n).timeBoundT (l n)) 34 ∧
      PolyCost (fun n => supB ((familyLoaders S n).lenBoundT (l n))) 17 := by
  intro l
  let first := fun n => map DecLayout.bggPort (bggLoader S n (N S n) (K S n) (columns (m S n)))
  let last := fun n => gswLoader S n (N S n) (K S n)
  have bgg := loader_bounds S hS
  have gsw := mapped_straight_cost DecLayout.gswPort last (fun n => (first n).lenBoundT (l n))
    (fun n => gsw_free ..) (gsw_count S) bgg.2
  exact seq_bounds first (fun n => map DecLayout.gswPort (last n)) l bgg.1 gsw (by decide)

private def gswPorts : Fin 256 ↪ Fin 796 where
  toFun := DecLayout.gswPort
  inj' := by
    intro i j eq
    apply Fin.ext
    simpa [DecLayout.gswPort] using congrArg Fin.val eq

set_option maxRecDepth 12000 in
theorem static_lengths (S n N K d : ℕ) (i : Fin 256)
    (hg : i ≠ ValVM.tWd ValVM.GS) (hd : i ≠ ValVM.tWd ValVM.GST) (l : Fin 796 → ℕ) :
    let out := (DecLayout.loaders S n N K d).lenBoundT l
    out (DecLayout.bggPort i) = (bggTemplate S n N K i).length ∧
      out (DecLayout.gswPort i) = (gswTemplate S n N K i).length := by
  dsimp only [DecLayout.loaders,lenBoundT]
  have member : i ∈ staticPorts := by simp [staticPorts,hg,hd]
  have disjoint (j : Fin 256) : gswPorts j ≠ physicalPorts i := by
    intro e
    have eq := congrArg Fin.val e
    change 256+(28+(256+j.val)) = 256+(28+i.val) at eq
    omega
  let p := bggLoader S n N K d
  let q := gswLoader S n N K
  have left := lenBoundT_of_preserves (physicalPorts i) (map gswPorts q)
    (preserves_map_of_not_mem disjoint q) ((map physicalPorts p).lenBoundT l)
  have bl := lenBoundT_map_apply physicalPorts p l i
  have gl := lenBoundT_map_apply gswPorts q ((map physicalPorts p).lenBoundT l) i
  constructor
  · refine left.trans (bl.trans ?_)
    change (setTapes _ staticPorts).lenBoundT _ i = _
    simp only [setTapes_lengths,member,ite_true]
  · refine gl.trans ?_
    change (setTapes _ staticPorts).lenBoundT _ i = _
    simp only [setTapes_lengths,member,ite_true]

/-- Both physical circuit loops receive exactly the compiler's gate count as their clock counter. -/
theorem circuit_counts (S n : ℕ) (hS : 0 < S) :
    let out := (familyLoaders S n).lenBoundT (Decryption.circuitEntry S hS n)
    out (DecLayout.bggPort (ValVM.tWd ValVM.GCNT)) = 3+n*(S*1020) ∧
      out (DecLayout.gswPort (ValVM.tWd ValVM.GCNT)) = 3+n*(S*1020) := by
  have h := static_lengths S n (N S n) (K S n) (columns (m S n)) (ValVM.tWd ValVM.GCNT)
    (by decide) (by decide) (Decryption.circuitEntry S hS n)
  have count (V slot : ℕ) (one zero : List Bool) :
      (wireTemplates S n (N S n) (K S n) (3+n*(S*1020)) V slot one zero ValVM.GCNT).length =
        3+n*(S*1020) := List.length_replicate ..
  simpa only [bggTemplate,gswTemplate,ValVM.enc_tWd,count] using h

/-- Both loaded circuit banks carry a reference word of degree ten for the
physical clock comparison on each gadget call. -/
theorem circuit_reference (S n : ℕ) (hS : 0 < S) :
    let out := (familyLoaders S n).lenBoundT (Decryption.circuitEntry S hS n)
    (n+1)^10 ≤ out (DecLayout.bggPort (ValVM.tS 89)) ∧
      (n+1)^10 ≤ out (DecLayout.gswPort (ValVM.tS 89)) := by
  have h := static_lengths S n (N S n) (K S n) (columns (m S n)) (ValVM.tS 89)
    (by decide) (by decide) (Decryption.circuitEntry S hS n)
  have len (r : ℕ) (gad : List Bool) :
      (cipherGateStore (N S n) (K S n) (K S n+1) r gad 89).length =
      2*(K S n+1)*(2*(K S n+1)*(N S n*K S n)) := List.length_replicate ..
  simp only [bggTemplate,gswTemplate,ValVM.enc_tS,len] at h
  have hs : n+1 ≤ scale (m S n) := by
    have hidx := index_le (parameterIndex S n)
    have hn := Nat.mul_le_mul_left n (show 1 ≤ S*1020 by omega)
    unfold parameterIndex at hidx
    change _ ≤ scale (128*(3+n*(S*1020)))
    omega
  have hk : (n+1)^2 ≤ K S n := (Nat.pow_le_pow_left hs 2).trans
    ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 27)).trans_eq (modulusBits_eq _).symm)
  have hd : (n+1)^4 ≤ N S n := (Nat.pow_le_pow_left hs 4).trans
    ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 36)).trans_eq (degree_eq _).symm)
  have hf : (n+1)^2 ≤ 2*(K S n+1) := by omega
  have bound : (n+1)^10 ≤ 2*(K S n+1)*(2*(K S n+1)*(N S n*K S n)) := by
    rw [show (n+1)^10 = (n+1)^2*((n+1)^2*((n+1)^4*(n+1)^2)) by ring]
    exact Nat.mul_le_mul hf (Nat.mul_le_mul hf (Nat.mul_le_mul hd hk))
  exact ⟨bound.trans_eq h.1.symm,bound.trans_eq h.2.symm⟩

noncomputable def loaderClock (S : ℕ) (hS : 0 < S) (n : ℕ) :=
  Decryption.frontClock S hS n + (Decryption.distributionClock S hS n +
    (familyLoaders S n).timeBoundT (Decryption.circuitEntry S hS n))

/-- All parsing and initialization up to the first instruction of the two circuit evaluators. -/
theorem loader_clock_tight (S : ℕ) (hS : 0 < S) :
    TightCost (loaderClock S hS) (.polynomial 34 (by decide)) := by
  have upper := (Decryption.front_upper S hS).add ((Decryption.distribution_clock_upper S hS).add
    (both_loader_bounds S hS).1)
  apply TightCost.of_polynomial _ (upper.costLe (by decide)) 1
  apply Filter.Eventually.of_forall
  intro n
  have lower : n^34 ≤ loaderClock S hS n :=
    (Decryption.front_clock_lower S n hS).trans (Nat.le_add_right ..)
  rw [one_mul]
  convert (show (n : ℝ)^34 ≤ (loaderClock S hS n : ℝ) from by exact_mod_cast lower) using 1
  all_goals first | rfl | norm_num

theorem loader_clock_le_machine (S n : ℕ) (hS : 0 < S) :
    loaderClock S hS n ≤ (Decryption.machine S n hS).time := by
  let m := parameterIndex S n
  let c := config m (predicateBound S n)
  have loaders := DecLayout.loaders_clock_le S n (N S n) (K S n) (columns m)
    (RingBTVW.Prog.decFinB (digit_capacity m) c n).flat (Decryption.circuitEntry S hS n)
  have bound := Nat.add_le_add_left (Nat.add_le_add_left loaders (Decryption.distributionClock S hS n))
    (Decryption.frontClock S hS n)
  exact (bound.trans (Nat.le_add_left ..)).trans (Nat.le_add_right ..)

private theorem seq_machine_clock {j : ℕ} (p q r : Tape.Prog j) (input out : Fin j) (bound : ℕ) :
    let l := Tape.Prog.inputBound input bound
    let l' := p.lenBoundT l
    let l'' := q.lenBoundT l'
    ((XProg.prog (p.seq (q.seq r))).toMachineT input out bound).time =
      (2*bound+2) + (p.timeBoundT l + (q.timeBoundT l' + r.timeBoundT l'')) +
        (2*r.lenBoundT l'' out+2) := rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
/-- Exact clock after separating the two circuit evaluations and the decoding arithmetic. -/
theorem machine_clock (S n : ℕ) (hS : 0 < S) :
    let c := config (m S n) (predicateBound S n)
    let f := (RingBTVW.Prog.decFinB (digit_capacity (m S n)) c n).flat
    let l := Decryption.circuitEntry S hS n
    let tail := finishRowProgram (N S n) (K S n) f
    (Decryption.machine S n hS).time = (2*Decryption.inputBound S n hS+2) +
      (loaderClock S hS n + tail.timeBoundT ((familyLoaders S n).lenBoundT l)) + 8 := by
  intro c f l tail
  let prog := decryptProgram S n (N S n) (K S n) c.d f
  have output : prog.lenBoundT l 0 = 3 := DecLayout.finish_output _ _ f 3
    (RingBTVW.Prog.decFinB_output (hk := digit_capacity (m S n)) (c := c) n) _
  unfold Decryption.machine Decryption.program
  rw [seq_machine_clock]
  change (2*Decryption.inputBound S n hS+2) + (Decryption.frontClock S hS n +
    (Decryption.distributionClock S hS n + prog.timeBoundT l)) + (2*prog.lenBoundT l 0+2) = _
  rw [output,show prog.timeBoundT l = _ from DecLayout.decryptProgram_clock S n (N S n) (K S n) c.d f l]
  simp only [loaderClock,Nat.add_assoc]
  rfl

end BggLoaderCost
end AdvancedEncryption.RingBTVW.LayerProgram
