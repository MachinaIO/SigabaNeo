import PE.RingBTVW.LayerRowStreams

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids

open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.ValVM
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo Fresh Family PE.BranchingProgram

/-- Install the constant register, interleave the three input streams, then pad
the unassigned slots and restore all fixed templates. -/
def jointLoader (N K k r count padding : ℕ) (one : List Bool) (fixed : Store 256) : Tape.Prog 256 :=
  (putW (tWd GST) one).seq <| (zipJointRows N K k r count).seq <|
    (emitBits (tWd GST) (List.replicate padding one).flatten).seq <|
    (tl (tWd GS)).seq (setTapes fixed ((List.finRange 256).filter fun i => i != tWd GS && i != tWd GST))

/-- Count both branches of every serialized row and every literal installed in
the register bank. The bound applies to any initial contents of the bank. -/
theorem jointLoader_count (N K k r count padding : ℕ) (one : List Bool) (fixed : Store 256)
    (L : ℕ) (fit : ∀ i, (fixed i).length ≤ L) :
    let p := jointLoader N K k r count padding one fixed
    p.LoopFree ∧ p.pcount ≤ (one.length+1) +
      ((count*(2*lenA N K k r + 2*lenA N K k 1 + 2*(N*K) + 6)+1) +
      ((padding*one.length+1) + (1 + (256*(L+1)+1)))) := by
  let ports := (List.finRange 256).filter (fun i => i != tWd GS && i != tWd GST)
  have cnt := setTapes_count fixed L fit ports
  have portCount : ports.length ≤ 256 := (List.length_filter_le ..).trans_eq (List.length_finRange ..)
  have last := cnt.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (L+1) portCount) 1)
  refine ⟨⟨loopFree_putW ..,(zipJointRows_count ..).1,(emitBits_count ..).1,trivial,setTapes_loopFree ..⟩,?_⟩
  simp only [jointLoader,pcount,pcount_putW,(zipJointRows_count ..).2,(emitBits_count ..).2,
    tl,List.length_flatten,List.map_replicate,List.sum_replicate,nsmul_eq_mul,Nat.cast_id]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left last _) _) _) _

theorem jointLoader_run {N K k r : ℕ} {ι : Type} (entries : List ι)
    (B : ι → Matrix (Fin r) (Fresh.Col k) (Rq N K)) (C : ι → Matrix (Fin 1) (Fresh.Col k) (Rq N K))
    (x : ι → Bool) (one : List Bool) (padding : ℕ) (fixed s : Store 256) (tb tc tx : List Bool)
    (hb : s tX0 = entries.flatMap (fun i => colsW N K k r (B i)) ++ tb)
    (hc : s tX1 = entries.flatMap (fun i => colsW N K k 1 (C i)) ++ tc)
    (hx : s tX2 = entries.map x ++ tx) :
    let words := entries.flatMap fun i => cipherWire (B i,C i,bitR (R := Rq N K) (x i))
    (jointLoader N K k r entries.length padding one fixed).run s =
      Function.update (Function.update fixed (tWd GST) (one ++ words ++ (List.replicate padding one).flatten))
        (tWd GS) (s (tWd GS)).tail := by
  intro words
  let z := Function.update s (tWd GST) one
  have hs : tWd GS ≠ tWd GST := by decide
  have zipped := zipJointRows_run entries B C x tb tc tx z
    ((Function.update_of_ne (by decide : tX0 ≠ tWd GST) ..).trans hb)
    ((Function.update_of_ne (by decide : tX1 ≠ tWd GST) ..).trans hc)
    ((Function.update_of_ne (by decide : tX2 ≠ tWd GST) ..).trans hx)
  let p := (zipJointRows N K k r entries.length).run z
  have stream : p (tWd GS) = s (tWd GS) := zipped.2.trans (Function.update_of_ne hs ..)
  have bank : p (tWd GST) = one ++ words := zipped.1
  simp only [jointLoader,run_seq,run_putW,emitBits_run,run_tail,setTapes_run]
  change (fun i => if i ∈ _ then fixed i else Function.update
    (Function.update p (tWd GST) (p (tWd GST) ++ _)) (tWd GS)
    ((Function.update p (tWd GST) _ (tWd GS)).tail) i) = _
  funext i
  by_cases ix : i = tWd GS <;> by_cases iy : i = tWd GST <;>
    simp [ix,iy,hs,hs.symm,stream,bank]

theorem jointLoader_cert (N K k r count padding : ℕ) (one : List Bool) (fixed : Store 256) :
    (jointLoader N K k r count padding one fixed).WF ∧
    (jointLoader N K k r count padding one fixed).CoinFree :=
  wf_coinFree_seq ⟨wf_putW ..,coinFree_putW ..⟩ (wf_coinFree_seq (zipJointRows_cert ..)
    (wf_coinFree_seq (emitBits_cert ..) (wf_coinFree_seq ⟨trivial,rfl⟩ ⟨setTapes_wf ..,setTapes_det ..⟩)))

def gswRowLoader (S n N K : ℕ) :=
  jointLoader N K (K+1) 2 (n*8) (operandWidth S n-n*8) (gswConstant N K (K+1)) (gswTemplate S n N K)

private abbrev labels (N k n : ℕ) := Enum.list (α := Input n × BI N k)

def bggRowLoader (S n N K : ℕ) :=
  jointLoader N K (K+1) 1 (labels N (K+1) n).length (operandWidth S n-n*8)
    (bggConstant N K (K+1)) (bggTemplate S n N K)

private theorem familyLoader_count {N K k r count padding L : ℕ → ℕ}
    {one : ℕ → List Bool} {fixed : ℕ → Store 256} {a b c d e f g h : ℕ}
    (hn : PolyCost N a) (hk : PolyCost K b) (hd : PolyCost k c) (hr : PolyCost r d)
    (hc : PolyCost count e) (hp : PolyCost padding f) (hw : PolyCost (fun n => (one n).length) g)
    (hL : PolyCost L h) (fit : ∀ n i, (fixed n i).length ≤ L n) :
    ∃ v, PolyCost (fun n => (jointLoader (N n) (K n) (k n) (r n) (count n) (padding n)
      (one n) (fixed n)).pcount) v := by
  let two := PolyCost.const 2
  let unit := PolyCost.const 1
  let ring := hn.mul hk
  let cols := two.mul hd
  let matrix := (hr.mul cols).mul ring
  let row := (unit.mul cols).mul ring
  let zip := (hc.mul ((((two.mul matrix).add (two.mul row)).add (two.mul ring)).add (PolyCost.const 6))).add unit
  let init := ((PolyCost.const 256).mul (hL.add unit)).add unit
  exact ⟨_,((hw.add unit).add (zip.add (((hp.mul hw).add unit).add (unit.add init)))).mono
    (fun n => (jointLoader_count _ _ _ _ _ _ _ _ _ (fit n)).2)⟩

set_option maxHeartbeats 1200000 in
attribute [local irreducible] PolyCost in
/-- Polynomial straight-line counts for the two different register layouts used
in the selected-key computation. -/
theorem rowLoader_counts (S : ℕ) :
    let N n := degree (parameterIndex S n)
    let K n := modulusBits (parameterIndex S n)
    (∃ a, PolyCost (fun n => (gswRowLoader S n (N n) (K n)).pcount) a) ∧
    ∃ b, PolyCost (fun n => (bggRowLoader S n (N n) (K n)).pcount) b := by
  intro N K
  have hn : PolyCost N 4 := ring_upper S
  have hk : PolyCost K 2 := width_upper S
  have hd := hk.add (PolyCost.const 1)
  let idx : PolyCost (fun n : ℕ => n) 1 := PolyCost.index
  have attr := idx.mul (PolyCost.const 8)
  have width : PolyCost (operandWidth S) 1 := by
    unfold operandWidth
    exact ((attr.add (PolyCost.const 1)).add ((PolyCost.const 3).add (idx.mul (PolyCost.const (S*1020)))))
  have pad := width.sub (fun n => n*8)
  let cols := (PolyCost.const 2).mul hd
  let ring := hn.mul hk
  let row := ((PolyCost.const 1).mul cols).mul ring
  let two := ((PolyCost.const 2).mul cols).mul ring
  let bits := (PolyCost.const 2).mul (cols.mul (hd.mul hn))
  constructor
  · obtain ⟨L,hL,fit⟩ := BggLoaderCost.gsw_template_upper S
    apply familyLoader_count (g := 8) hn hk hd (PolyCost.const 2) attr pad _ hL fit
    simp only [BggLoaderCost.gswConstant_length,lenA]
    exact (two.add row).add ring
  · obtain ⟨L,hL,fit⟩ := BggLoaderCost.template_size_upper S
    apply familyLoader_count (e := 9) (g := 16) hn hk hd (PolyCost.const 1) _ pad _ hL fit
    · simp only [labels,Input,BI,Enum.length_prod,RingBTVW.Algo.len_fin]
      exact attr.mul bits
    · have lengthEq (x y : ℕ) : (bggConstant x y (y+1)).length =
          (2*((2*(y+1))*((y+1)*x)))*(lenA x y (y+1) 1+lenA x y (y+1) 1+x*y) := by
        rw [bggConstant_length]; simp only [Enum.length_prod,RingBTVW.Algo.len_fin]
      simp only [lengthEq,lenA]
      exact bits.mul ((row.add row).add ring)

set_option backward.isDefEq.respectTransparency false in
theorem gswRowLoader_run {S t N K : ℕ} (e : RegisterExecution S (t+1))
    (Ψ : Input (t+1) → Matrix (Fin 2) (Fresh.Col (K+1)) (Rq N K))
    (R : Input (t+1) → Matrix (Fin 1) (Fresh.Col (K+1)) (Rq N K)) (x : Input (t+1) → Bool)
    (s : Store 256) (tb tc tx : List Bool)
    (hb : s tX0 = (List.finRange ((t+1)*8)).flatMap (fun i => colsW N K (K+1) 2 (Ψ i)) ++ tb)
    (hc : s tX1 = (List.finRange ((t+1)*8)).flatMap (fun i => colsW N K (K+1) 1 (R i)) ++ tc)
    (hx : s tX2 = (List.finRange ((t+1)*8)).map x ++ tx) (stream : s (tWd GS) = e.word) :
    (gswRowLoader S (t+1) N K).run s = gswJointStore e Ψ R (fun i => bitR (R := Rq N K) (x i)) := by
  let n := t+1
  let inputs := List.finRange (n*8)
  let one := gswConstant N K (K+1)
  have build := jointLoader_run inputs Ψ R x one (operandWidth S n-n*8) (gswTemplate S n N K) s tb tc tx hb hc hx
  rw [show inputs.length = n*8 from List.length_finRange ..] at build
  apply build.trans
  have bank : one ++ inputs.flatMap (fun i => cipherWire (Ψ i,R i,bitR (R := Rq N K) (x i))) ++
      (List.replicate (operandWidth S n-n*8) one).flatten =
      (cipherBank S one (fun i => cipherWire (Ψ i,R i,bitR (R := Rq N K) (x i)))).flatten := by
    simp [cipherBank,List.flatMap_def,List.append_assoc,inputs]
    rfl
  rw [bank,stream,gswTemplate,update_tWd,update_tWd,← e.length_pos (by omega)]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem bggRowLoader_run {S t N K : ℕ} (e : RegisterExecution S (t+1))
    (B W : Input (t+1) × BI N (K+1) → Matrix (Fin 1) (Fresh.Col (K+1)) (Rq N K))
    (x : Input (t+1) × BI N (K+1) → Bool) (s : Store 256) (tb tc tx : List Bool)
    (hb : s tX0 = (labels N (K+1) (t+1)).flatMap (fun i => colsW N K (K+1) 1 (B i)) ++ tb)
    (hc : s tX1 = (labels N (K+1) (t+1)).flatMap (fun i => colsW N K (K+1) 1 (W i)) ++ tc)
    (hx : s tX2 = (labels N (K+1) (t+1)).map x ++ tx) (stream : s (tWd GS) = e.word) :
    (bggRowLoader S (t+1) N K).run s = bggStore e B W (fun i => bitR (R := Rq N K) (x i)) := by
  let n := t+1
  let Z := bggConstant N K (K+1)
  have build := jointLoader_run (labels N (K+1) n) B W x Z (operandWidth S n-n*8)
    (bggTemplate S n N K) s tb tc tx hb hc hx
  apply build.trans
  have bank : Z ++ (labels N (K+1) n).flatMap (fun j => cipherWire (B j,W j,bitR (R := Rq N K) (x j))) ++
      (List.replicate (operandWidth S n-n*8) Z).flatten = (cipherBank S Z
        (fun i => bw fun b => cipherWire (B (i,b),W (i,b),bitR (R := Rq N K) (x (i,b))))).flatten := by
    change Z ++ ((List.finRange (n*8)).product (Enum.list (α := BI N (K+1)))).flatMap
      (fun j => cipherWire (B j,W j,bitR (R := Rq N K) (x j))) ++ _ = _
    rw [RingBTVW.Algo.flatMap_product]
    simp [cipherBank,bw,List.flatMap_def,List.append_assoc]
    rfl
  rw [bank,stream,bggTemplate,update_tWd,update_tWd,← e.length_pos (by omega)]
  rfl

section Selected
open RingBTVW.Prog
variable (S t : ℕ)
local notation "n" => (t+1)
local notation "m" => (parameterIndex S n)
local notation "N" => (degree m)
local notation "K" => (modulusBits m)
local notation "k" => (digits m)
local notation "d" => (columns m)
local notation "cfg" => (config m (predicateBound S n))

private def rowPorts : Fin 2 ↪ Fin 256 :=
  ⟨![tX0,tX1], by decide⟩

/-- Prepare all three GSW operand streams from one serialized selected state. -/
noncomputable def selectedGswLoader (i : Fin d) : Tape.Prog 256 :=
  (cp tX2 tX0).seq <| (tailsP tX2 (fixLen (publicCodec n (digit_capacity m) cfg))).seq <|
    (clr tX1).seq <| (Tape.Prog.map rowPorts (selectedRowStreams S t i)).seq (gswRowLoader S n N K)

set_option backward.isDefEq.respectTransparency false in
theorem selectedGswLoader_run (e : RegisterExecution S n) (i : Fin d) (v : KeyWitness S t)
    (pk ct) (s : Store 256) (source : s tX0 = (selectedCodec S t).enc ((pk,ct),v))
    (stream : s (tWd GS) = e.word) :
    (selectedGswLoader S t i).run s = gswJointStore e v.Ψ
      (fun a => Lattices.rowOf (v.Rm a) i) (fun a => bitR (R := Rq N K) (inputBits v.attributeBits a)) := by
  let pub := publicCodec n (digit_capacity m) cfg
  let raw := (selectedCodec S t).enc ((pk,ct),v)
  let u := Function.update (Function.update s tX2 (raw.drop (fixLen pub))) tX1 []
  let g := selectedRowStreams S t i
  let mid := Function.extend (rowPorts : Fin 2 → Fin 256) (g.run (u ∘ rowPorts)) u
  have ui : u ∘ rowPorts = ![raw,[]] := by
    funext j
    fin_cases j <;> simp [u,rowPorts,Function.comp_apply,tX0,tX1,tX2]; exact source
  have first := rowPorts.injective.extend_apply (g.run (u ∘ rowPorts)) u 0
  have second := rowPorts.injective.extend_apply (g.run (u ∘ rowPorts)) u 1
  change mid tX0 = _ at first
  change mid tX1 = _ at second
  rw [ui,selectedRowStreams_run] at first second
  have other (j : Fin 256) (h₀ : j ≠ tX0) (h₁ : j ≠ tX1) : mid j = u j := by
    apply extend_apply_of_not_mem
    intro a
    fin_cases a
    · exact h₀.symm
    · exact h₁.symm
  have attr : ∃ rest, raw.drop (fixLen pub) = (List.finRange (n*8)).map (inputBits v.attributeBits) ++ rest := by
    change ∃ rest, List.drop _ (((pub.enc pk) ++ (Growing.encAttribute n v.attributeBits ++ _)) ++ _) = _
    have drop (a b : List Bool) : (pub.enc pk ++ a ++ b).drop (fixLen pub) = a ++ b := by
      have h (len : ℕ) (hl : len = (pub.enc pk).length) : (pub.enc pk ++ a ++ b).drop len = a ++ b := by
        rw [hl,List.append_assoc,List.drop_left]
      exact h _ (pub.length pk).symm
    rw [drop,List.append_assoc,Encryption.input_bits_word]
    exact ⟨_,rfl⟩
  obtain ⟨rest,ha⟩ := attr
  have go : (selectedGswLoader S t i).run s = (gswRowLoader S n N K).run mid := by
    simp only [selectedGswLoader,run_seq,run_copy,run_tailsP,run_clear,run_map rowPorts.injective,source,Function.update_self,Function.update_idem]
    rfl
  rw [go]
  apply gswRowLoader_run e v.Ψ (fun a => Lattices.rowOf (v.Rm a) i) (inputBits v.attributeBits) mid _ _ rest
  · rw [first]
    apply congrArg (· ++ _)
    change ((List.finRange (n*8)).map v.Ψ).flatMap _ = _
    simp only [List.flatMap_map,matEnc_cols]
    rfl
  · exact second
  · rw [other _ (by decide) (by decide)]
    simpa only [u,Function.update_of_ne (by decide : tX2 ≠ tX1),Function.update_self] using ha
  · rw [other _ (by decide) (by decide)]
    simpa only [u,Function.update_of_ne (by decide : tWd GS ≠ tX1),
      Function.update_of_ne (by decide : tWd GS ≠ tX2)] using stream

/-- The BGG operands use the public key's B rows, the witness's W rows and
coefficient bits of the witness's GSW matrices. -/
noncomputable def selectedBggLoader (i : Fin d) : Tape.Prog 256 :=
  (cp tX2 tX0).seq <| (clr tX1).seq <| (Tape.Prog.map rowPorts (selectedRowStreams S t i)).seq <|
    (cp 1 tX0).seq <| (Tape.Prog.map bitPorts (cipherBitsProgram N K k n)).seq <|
    (cp tX0 tX2).seq <| (tailsP tX0 (arrayOffset N K k d)).seq <|
    (cp tX2 0).seq <| (tailsP tX1 ((n*8)*lenA N K k 1)).seq (bggRowLoader S n N K)

set_option backward.isDefEq.respectTransparency false in
theorem selectedBggLoader_run (e : RegisterExecution S n) (i : Fin d) (v : KeyWitness S t)
    (pk ct) (s : Store 256) (source : s tX0 = (selectedCodec S t).enc ((pk,ct),v))
    (stream : s (tWd GS) = e.word) :
    (selectedBggLoader S t i).run s = bggStore e pk.Bj (fun a => Lattices.rowOf (v.W a) i)
      (fun j => bitR (R := Rq N K) (coeffBool (v.Ψ j.1) j.2)) := by
  let raw := (selectedCodec S t).enc ((pk,ct),v)
  let u := Function.update (Function.update s tX2 raw) tX1 []
  let g := selectedRowStreams S t i
  let mid := Function.extend (rowPorts : Fin 2 → Fin 256) (g.run (u ∘ rowPorts)) u
  have ui : u ∘ rowPorts = ![raw,[]] := by
    funext j
    fin_cases j <;> simp [u,rowPorts,Function.comp_apply,tX0,tX1,tX2]; exact source
  have fst := rowPorts.injective.extend_apply (g.run (u ∘ rowPorts)) u 0
  have snd := rowPorts.injective.extend_apply (g.run (u ∘ rowPorts)) u 1
  change mid tX0 = _ at fst
  change mid tX1 = _ at snd
  rw [ui,selectedRowStreams_run] at fst snd
  have away (j : Fin 256) (h₀ : j ≠ tX0) (h₁ : j ≠ tX1) : mid j = u j := by
    apply extend_apply_of_not_mem
    intro a
    fin_cases a
    · exact h₀.symm
    · exact h₁.symm
  let a := Function.update mid 1 (mid tX0)
  let bits := (cipherBitsProgram N K k n).run (a ∘ bitPorts)
  let b := Function.extend (bitPorts : Fin 13 → Fin 256) bits a
  have bitEq := cipherBitsProgram_fields (digit_capacity m) (by change K ≤ K+1; omega) v.Ψ
    (a ∘ bitPorts) _ (by simpa [a,bitPorts] using fst)
  have b0 : b 0 = bits 0 := bitPorts.injective.extend_apply bits a 0
  have other (j : Fin 256) (hj : 13 ≤ j.val) : b j = mid j := by
    have far (l : Fin 13) : bitPorts l ≠ j := by
      intro eq
      have h : (bitPorts l).val < 13 := l.isLt
      rw [eq] at h
      omega
    rw [show b j = a j from extend_apply_of_not_mem bits a far]
    exact Function.update_of_ne (by intro eq; subst j; contradiction) ..
  let rows := (Enum.list (α := Input n)).flatMap (fun a => rowW N K k (Lattices.rowOf (v.Rm a) i))
  have len : rows.length = (n*8)*lenA N K k 1 := by
    unfold rows
    rw [RingBTVW.Prog.length_flatMap_const (fun a => rowW N K k (Lattices.rowOf (v.Rm a) i)) (lenA N K k 1) _ (fun _ => length_matW ..),RingBTVW.Algo.len_fin]
  let B := (matEnc («N» := N) («K» := K) (Fin 1) (Fin d)).enc
  let T := (matEnc («N» := N) («K» := K) (Fin 1) (TrapCol k)).enc
  let tail := ((ringEnc N K).enc pk.p ++ (witnessCodec S t).enc v) ++ (Encryption.ciphertextCodec (digit_capacity m) cfg n).enc ct
  have publicRows : raw.drop (arrayOffset N K k d) = (labels N k n).flatMap
      (fun j => colsW N K k 1 (pk.Bj j)) ++ tail := by
    have size : arrayOffset N K k d = (B pk.B₀).length + (T pk.B₁).length := by
      simp [B,T,arrayOffset,FixedEnc.length]
    let array := (FixedEnc.fun (α := Input n × BI N k) (matEnc («N» := N) («K» := K) (Fin 1) (Fresh.Col k))).enc pk.Bj
    have encoded : array = (labels N k n).flatMap (fun j => colsW N K k 1 (pk.Bj j)) := by
      change ((labels N k n).map pk.Bj).flatMap _ = _
      simp only [List.flatMap_map,matEnc_cols]
    change List.drop _ (((B pk.B₀ ++ (T pk.B₁ ++ (array ++ _))) ++ _) ++ _) = _
    simp only [size,← List.drop_drop,List.append_assoc,List.drop_left,encoded,tail]
  let z := Function.update (Function.update (Function.update b tX0 ((b tX2).drop (arrayOffset N K k d))) tX2 (b 0))
    tX1 ((b tX1).drop ((n*8)*lenA N K k 1))
  have go : (selectedBggLoader S t i).run s = (bggRowLoader S n N K).run z := by
    simp only [selectedBggLoader,run_seq,run_copy,run_tailsP,run_clear,run_map rowPorts.injective,
      run_map bitPorts.injective,source,Function.update_self,Function.update_idem]
    rfl
  rw [go]
  apply bggRowLoader_run e pk.Bj (fun a => Lattices.rowOf (v.W a) i) (fun j => coeffBool (v.Ψ j.1) j.2) z tail [] []
  · have kept : b tX2 = raw := by
      rw [other _ (by decide),away _ (by decide) (by decide)]
      simp [u,tX1,tX2]
    simp only [z,Function.update_of_ne (by decide : tX0 ≠ tX1),
      Function.update_of_ne (by decide : tX0 ≠ tX2),Function.update_self,kept]
    exact publicRows
  · simp only [z,Function.update_self,List.append_nil,other _ (by decide : 13 ≤ tX1.val),snd]
    change (rows ++ _).drop _ = _
    rw [← len,List.drop_left]
    rfl
  · simp only [z,Function.update_of_ne (by decide : tX2 ≠ tX1),Function.update_self,b0,List.append_nil]
    exact bitEq
  · simp only [z,Function.update_of_ne (by decide : tWd GS ≠ tX1),
      Function.update_of_ne (by decide : tWd GS ≠ tX2),Function.update_of_ne (by decide : tWd GS ≠ tX0),
      other _ (by decide : 13 ≤ (tWd GS).val),away (tWd GS) (by decide) (by decide),u]
    exact stream

open PE.TapeBanks

/-- Copy the selected state and instruction word across the two register banks,
compute the BGG and GSW rows, and add their encodings on the output tape. -/
noncomputable def selectedTrapdoorRow (i : Fin d) : Tape.Prog 540 :=
  let copy (j : Fin 256) : Tape.Prog 512 := cp (Fin.natAdd 256 j) (Fin.castAdd 256 j)
  (second 28 ((copy tX0).seq ((copy (tWd GS)).seq
    ((first 256 (selectedBggLoader S t i)).seq (second 256 (selectedGswLoader S t i)))))).seq
      (trapdoorRowProgram N K)

theorem selectedTrapdoorRow_run (e : RegisterExecution S n) (i : Fin d) (v : KeyWitness S t)
    (pk ct) (s scratch : Store 256) (source : s tX0 = (selectedCodec S t).enc ((pk,ct),v))
    (stream : s (tWd GS) = e.word) :
    (selectedTrapdoorRow S t i).run (cipherMachineStore N K s scratch) 0 =
      rowW N K k (Lattices.rowOf (simKeyMat (S := ringAt m n) v.Rm (inputBits v.attributeBits) v.W v.Ψ pk.Bj e.predicate) i) := by
  simp only [selectedTrapdoorRow,cipherMachineStore,run_seq,second_run,copy_to_second,first_run]
  rw [selectedBggLoader_run S t e i v pk ct _ source stream,selectedGswLoader_run S t e i v pk ct]
  · have he : (fun j => bitR (R := Rq N K) (coeffBool (v.Ψ j.1) j.2)) = bitsOf (ringAt m n) v.Ψ :=
      funext fun j => (Encryption.bitsOf_eq («n» := n) (digit_capacity m) v.Ψ j).symm
    have row := trapdoorRow_run e (Nat.two_pow_pos _) (digit_capacity m) pk (inputBits v.attributeBits) v.Rm v.W v.Ψ i
    dsimp only at row
    change (trapdoorRowProgram N K).run (cipherMachineStore N K (bggStore e pk.Bj _ (bitsOf (ringAt m n) v.Ψ)) _) 0 = _ at row
    rw [← he] at row
    exact row
  · simpa only [Function.update_of_ne (by decide : tX0 ≠ tWd GS),Function.update_self] using source
  · simpa only [Function.update_self] using stream

theorem selectedGswLoader_cert (i : Fin d) : (selectedGswLoader S t i).WF ∧ (selectedGswLoader S t i).CoinFree :=
  wf_coinFree_seq ⟨trivial,rfl⟩ (wf_coinFree_seq ⟨wf_tailsP ..,coinFree_tailsP ..⟩ (wf_coinFree_seq
    ⟨trivial,rfl⟩ (wf_coinFree_seq (wf_coinFree_map _ rowPorts.injective (selectedRowStreams_cert ..)) (jointLoader_cert ..))))

theorem selectedBggLoader_cert (i : Fin d) : (selectedBggLoader S t i).WF ∧ (selectedBggLoader S t i).CoinFree :=
  wf_coinFree_seq ⟨trivial,rfl⟩ (wf_coinFree_seq ⟨trivial,rfl⟩ (wf_coinFree_seq
    (wf_coinFree_map _ rowPorts.injective (selectedRowStreams_cert ..)) (wf_coinFree_seq ⟨trivial,rfl⟩
      (wf_coinFree_seq (wf_coinFree_map _ bitPorts.injective (cipherBitsProgram_cert ..)) (wf_coinFree_seq
        ⟨trivial,rfl⟩ (wf_coinFree_seq ⟨wf_tailsP ..,coinFree_tailsP ..⟩ (wf_coinFree_seq
          ⟨trivial,rfl⟩ (wf_coinFree_seq ⟨wf_tailsP ..,coinFree_tailsP ..⟩ (jointLoader_cert ..)))))))))

theorem selectedTrapdoorRow_cert (i : Fin d) : (selectedTrapdoorRow S t i).WF ∧ (selectedTrapdoorRow S t i).CoinFree :=
  wf_coinFree_seq (second_cert _ (wf_coinFree_seq ⟨trivial,rfl⟩ (wf_coinFree_seq ⟨trivial,rfl⟩
    (wf_coinFree_seq (first_cert _ (selectedBggLoader_cert ..)) (second_cert _ (selectedGswLoader_cert ..)))) ))
    (addRegisterRows_cert _ _ _ (wf_coinFree_seq gswProgram_cert (wf_coinFree_seq ⟨wf_tailsP ..,coinFree_tailsP ..⟩
      (wf_coinFree_seq ⟨trivial,rfl⟩ ⟨Tape.Prog.wf_appendP ..,Tape.Prog.coinFree_appendP ..⟩))))

end Selected
end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids
