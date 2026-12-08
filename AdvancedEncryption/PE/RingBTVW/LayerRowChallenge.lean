import PE.RingBTVW.LayerRowState
import PE.RingBTVW.Prog.ChalITime

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids
open SigabaNeo SigabaNeo.Encode Family Fresh
open AdvancedEncryption.RingBTVW.Prog

set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

private abbrev m (S n : ℕ) := parameterIndex S n
private noncomputable abbrev cfg (S n : ℕ) := config (m S n) (predicateBound S n)
private noncomputable abbrev pub (S n : ℕ) := publicCodec n (digit_capacity (m S n)) (cfg S n)
private noncomputable abbrev cipher (S n : ℕ) := Encryption.ciphertextCodec (digit_capacity (m S n)) (cfg S n) n

/-- Offset of the most significant bit of the constant coefficient of the final
ring field, measured from the beginning of the encoded ciphertext. -/
noncomputable def shiftOffset (S n : ℕ) :=
  let N := degree (m S n)
  let K := modulusBits (m S n)
  fixLen (cipher S n) - N*K + (K-1)

private theorem shift_layout {N K k n : ℕ} (hk : 2^K < 2^k) (c : Conf N K k)
    (hN : 0 < N) (hK : 1 ≤ K) (ct : Ciphertext (paramsAt n hk) (Fin c.d) (TrapCol k)) :
    let codec := Encryption.ciphertextCodec hk c n
    let offset := fixLen codec - N*K + (K-1)
    offset < (codec.enc ct).length ∧
      codec.enc {ct with κ := ct.κ + (paramsAt (N := N) n hk).half} = flipAt offset (codec.enc ct) := by
  intro codec offset
  let headWord := ((FixedEnc.fun (α := Input n) (matEnc (N := N) (K := K) (Fin 2) (Fresh.Col k))).enc ct.Ψ) ++
    (matEnc (N := N) (K := K) (Fin 1) (Fin c.d)).enc ct.c₀ ++
    (matEnc (N := N) (K := K) (Fin 1) (TrapCol k)).enc ct.c₁ ++
    ((FixedEnc.fun (α := Input n × Fin 2 × Fresh.Col k × Fin k × Fin N)
      (matEnc (N := N) (K := K) (Fin 1) (Fresh.Col k))).enc ct.cj)
  let ring := ringEnc N K
  have layout (z : Rg N K) : codec.enc {ct with κ := z} = headWord ++ ring.enc z := by
    simp only [headWord,List.append_assoc]; rfl
  have base : codec.enc ct = headWord ++ ring.enc ct.κ := layout ct.κ
  have size := congrArg List.length base
  rw [codec.length, List.length_append,ring.length] at size
  have off : offset = headWord.length + (K-1) := by
    change fixLen codec - N*K + (K-1) = _
    change fixLen codec = headWord.length + N*K at size
    omega
  constructor
  · rw [off,codec.length]
    change fixLen codec = headWord.length + N*K at size
    change headWord.length+(K-1) < fixLen codec
    rw [size]
    have hk' := Nat.le_mul_of_pos_left K hN
    omega
  · rw [layout,base,off,flipAt_append_right]
    exact congrArg (headWord ++ ·) (ringEnc_add_half hk hN hK ct.κ)

/-- Drop the public-key field and encode the message using the final ring field. -/
noncomputable def challengeProgram (S n : ℕ) : Tape.XProg 7 :=
  chalBodyP (fixLen (pub S n)) (shiftOffset S n)

theorem challengeProgram_wf (S n : ℕ) : (challengeProgram S n).WF := wf_chalBodyP ..

/-- Any fixed-width prefix before the ciphertext may contain private key-simulation data. -/
theorem challenge_suffix_law (S t : ℕ) (prefixWord : List Bool) (v) (μ : Bool) :
    (chalBodyP prefixWord.length (shiftOffset S (t+1))).law
      (Tape.io2 (R := 5) (prefixWord ++ (cipher S (t+1)).enc v) [μ] []) =
      PMF.pure (Tape.io2 (R := 5) (shiftedView S t μ v) [] []) := by
  let idx := m S (t+1)
  have layout := shift_layout (n := t+1) (digit_capacity idx) (cfg S (t+1))
    (Nat.two_pow_pos _) (Nat.one_le_two_pow) v
  apply (law_chalBodyP prefixWord.length (shiftOffset S (t+1))
    prefixWord ((cipher S (t+1)).enc v) rfl layout.1 μ).trans
  cases μ
  · simp [shiftedView]; rfl
  · exact congrArg (fun w => PMF.pure (Tape.io2 (R := 5) w [] [])) layout.2.symm

/-- The actual challenge component returns the shifted ciphertext for both messages
and clears the message and all scratch tapes. -/
theorem challengeProgram_law (S t : ℕ) (v) (μ : Bool) :
    (challengeProgram S (t+1)).law (Tape.io2 (R := 5) ((jointCodec S (t+1)).enc v) [μ] []) =
      PMF.pure (Tape.io2 (R := 5) (shiftedView S t μ v.2) [] []) := by
  have h := challenge_suffix_law S t ((pub S (t+1)).enc v.1) v.2 μ
  rw [(pub S (t+1)).length] at h
  exact h

attribute [local irreducible] PolyCost

theorem field_degrees (S : ℕ) (hS : 0 < S) :
    PolyCost (fun n => fixLen (pub S n)) 17 ∧ PolyCost (shiftOffset S) 17 := by
  have width := joint_width_degree S hS
  have cipherWidth : PolyCost (fun n => fixLen (cipher S n)) 17 :=
    width.mono fun n => Nat.le_add_left ..
  exact ⟨width.mono fun n => Nat.le_add_right ..,
    (cipherWidth.add (width_upper S)).mono fun n => Nat.add_le_add (Nat.sub_le ..) (Nat.sub_le ..)⟩

theorem chal_size_degree {widths offsets : ℕ → ℕ} {d p : ℕ}
    (hd : PolyCost widths d) (hp : PolyCost offsets p) :
    PolyCost (fun i => (chalBodyP (widths i) (offsets i)).size) 1 := by
  let a := (PolyCost.const 195).mul hd.bitLength
  let b := (PolyCost.const 195).mul hp.bitLength
  apply (((a.add (PolyCost.const 36)).add (b.add (PolyCost.const 36))).add (PolyCost.const 10000)).mono
  intro n
  let D := widths n
  let P := offsets n
  have d := Tape.XProg.size_natP_le (k := 7) 3 4 D D.size (Nat.lt_size_self D)
  have p := Tape.XProg.size_natP_le (k := 7) 3 4 P P.size (Nat.lt_size_self P)
  change (chalBodyP D P).size ≤ (195*D.size+36+(195*P.size+36))+10000
  have fixed : (chalBodyP 0 0).size ≤ 10000 := by decide +kernel
  simp only [chalBodyP,dropF,flipP,Tape.XProg.withCount,Tape.XProg.size_seq,Tape.XProg.size_ifBit] at fixed ⊢
  omega

/-- Only the two offset literals depend on the layer count. Their compiled sizes
are logarithmic in those offsets; the rest is fixed control code. -/
theorem challengeProgram_size (S : ℕ) (hS : 0 < S) :
    PolyCost (fun n => (challengeProgram S n).size) 1 :=
  chal_size_degree (field_degrees S hS).1 (field_degrees S hS).2

theorem chal_clock_degree {D P E : ℕ → ℕ} {k : ℕ}
    (hd : PolyCost D k) (hp : PolyCost P k) (he : PolyCost E k) :
    PolyCost (fun n => (chalBodyP (D n) (P n)).timeBoundT
      (Tape.io2 (R := 5) (E n) 1 0)) (k+k) := by
  let C n := 1+E n+D n+P n
  have hc : PolyCost C k := by simpa using (((PolyCost.const 1).add he).add hd).add hp
  have clock : PolyCost (fun n => tChal (D n) (P n) (C n)) (k+k) := by
    unfold tChal tFlip tFH tMv tApp Tape.XProg.countT tBit
    simp only [Nat.zero_add,Nat.add_zero,Nat.mul_zero,Nat.mul_one,max_self]
    apply PolyCost.weaken
    · with_reducible
        repeat' first | exact hd | exact hp | exact hc | exact PolyCost.const _
                      | apply PolyCost.add | apply PolyCost.max | apply PolyCost.mul
    · simp only [Nat.zero_add,max_self,Nat.max_zero]
      omega
  apply clock.mono
  intro n
  apply time_chalBodyP (D n) (P n) (S := C n) (by dsimp only [C]; omega) (by dsimp only [C]; omega)
  intro i
  simp only [Tape.io2,Tape.XProg.shp,C]
  split_ifs <;> simp_all <;> omega

/-- The complete seven-tape routine takes O(n^34) steps even when the first
input tape is given the full state capacity of the reduction handlers. -/
theorem challengeProgram_clock (S : ℕ) (hS : 0 < S) (j : Step) :
    PolyCost (fun n => (challengeProgram S n).timeBoundT
      (Tape.io2 (R := 5) (rowStateBits S n hS j) 1 0)) 34 :=
  chal_clock_degree (field_degrees S hS).1 (field_degrees S hS).2 (row_state_degree S hS j)

/-- Per-tape certificate at the input prescribed by the generic challenge handler:
the answer occupies tape zero and every other tape has bound zero. -/
theorem challengeProgram_output (S : ℕ) (hS : 0 < S) (j : Step) :
    ∃ L : ℕ → ℕ, PolyCost L 17 ∧ ∀ n,
      (challengeProgram S n).lenBoundT
        (Tape.io2 (R := 5) (PE.Generic.sigBound (jointCodes S n hS) (rowBits S n j)) 1 0) ≤
        Tape.io2 (L n) 0 0 := by
  let E n := rowStateBits S n hS j
  let D n := fixLen (pub S n)
  let P := shiftOffset S
  let C n := 1+E n+D n+P n
  obtain ⟨hd,hp⟩ := field_degrees S hS
  have hc : PolyCost C 17 := (((PolyCost.const 1).add (row_state_degree S hS j)).add hd).add hp
  refine ⟨_,(PolyCost.const 2).mul ((hc.add hp).add (PolyCost.const 1)),fun n => ?_⟩
  apply len_chalBodyP (D n) (P n) (S := C n) (by dsimp only [C]; omega) (by dsimp only [C]; omega)
  intro i
  have sz : PE.Generic.sigBound (jointCodes S n hS) (rowBits S n j) ≤ E n := Nat.sub_le ..
  simp only [Tape.io2,Tape.XProg.shp,C]
  split_ifs <;> simp_all <;> omega

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids
