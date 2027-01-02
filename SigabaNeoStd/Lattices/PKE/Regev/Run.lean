import SigabaNeoStd.Lattices.PKE.Regev.RunLoop

/-!
# The laws of the algorithms of the Regev circuit

`keyGenSpec`, `encSpec` and `decSpec` prove the statements `KeyGenSpec`, `EncSpec` and `DecSpec`
of `SigabaNeoStd.Lattices.PKE.Regev.Spec`: each algorithm of the circuit, run as a program against any
stateful oracle, has the law of the scheme's algorithm on the words of keys and ciphertexts.

The proofs run the circuit symbolically (`regev_run`), push the run through the oracle
interpretation, read the coins as uniform keys, coins and errors (`unif_bits_vec`,
`unif_bits_err`) and compare the words.
-/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.PowerOfTwo

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.DSL SigabaNeo.Circuit SigabaNeo.Lattices Cslib Matrix
open Regev.Math (Zq Vec Mat Cipher Coins unif errors dim width rows noise)

private theorem eval_coins_unif (n : ℕ) :
    ProbComp.eval (Program.coins n) = (unif (Fin n → Bool)).map List.ofFn :=
  eval_coins n

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
theorem keyGenSpec : KeyGenSpec := by
  intro κ σ O s₀
  have h1 : 2 * (κ + rows κ * width κ) + 1 ≤
      2 * (κ + rows κ * width κ) + 2 * (dim κ * width κ) + 2 := by omega
  have h2 : 2 * (κ + rows κ * width κ) + 1 + (2 * (dim κ * width κ) + 1) ≤
      2 * (κ + rows κ * width κ) + 2 * (dim κ * width κ) + 2 := by omega
  have h3 : 2 * (κ + rows κ * width κ) + 2 * (dim κ * width κ) + 2 -
      (2 * (κ + rows κ * width κ) + 1) - (2 * (dim κ * width κ) + 1) = 0 := by omega
  simp only [prog, Program.runWith, Program.runOracle, algorithm?_keyGen, Implementation.run,
    body_keyGen, ↓all_decide_lt]
  simp only [kgAlg, kgBody]
  regev_run [h1, h2]
  simp only [OptionT.run_bind_lift, OptionT.run_pure, bind_assoc, pure_bind]
  simp only [ProbOracleComp.runWith_bind, runWith_queryW, ProbOracleComp.runWith_pure,
    ProbOracleComp.runWith_sample, eval_coins_unif, PMF.bind_map, Function.comp_def]
  rw [unif_bits_vec (dim κ) (width κ), unif_bits_err (rows κ) (noise κ + noise κ), seedLaw,
    Regev.Math.errors_eq]
  simp only [Function.comp_def, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun v => ?_)
  simp only [wordOf_single, chunks_one_of_length (List.length_ofFn (f := v)),
    flatMap_bitsBE_one_bitsToNats, ofFn_vecBits, chunks_vecWord]
  refine congrArg _ (funext fun r => ?_)
  refine congrArg _ (funext fun s => ?_)
  refine congrArg _ (funext fun D => ?_)
  simp only [matVec_entries _ _ _ _ (cbd_getD (K := width κ) D), ← vecWord_eq_unchunk,
    fit_bitsToNats (length_vecWord _), bitsToNats_append, h3, List.replicate_zero, List.append_nil,
    List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left,
    wordOf_single, flatMap_bitsBE_one_bitsToNats, natsToBits_bitsToNats,
    encodeTuple_cons, encodeTuple_nil, pkWord, skWord]
  rw [fit_bitsToNats (by simp), natsToBits_bitsToNats]

/-! ### Encryption -/

theorem length_input (κ : ℕ) : (input κ).length = κ := by
  simp [input]

theorem encodeTuple_three (a b c : List Bool) :
    encodeTuple [a, b, c] = frameBits a ++ frameBits b ++ (frameBits c ++ []) := by
  simp [encodeTuple_cons, List.append_assoc]

theorem take_bitsToNats (n : ℕ) (bs : List Bool) :
    (bitsToNats bs).take n = bitsToNats (bs.take n) := by
  simp [bitsToNats, List.map_take]

theorem drop_bitsToNats (n : ℕ) (bs : List Bool) :
    (bitsToNats bs).drop n = bitsToNats (bs.drop n) := by
  simp [bitsToNats, List.map_drop]

section Enc

variable {κ : ℕ} {ρ : Bits} (b : Vec (rows κ) (width κ)) (μ : Bool) (hρ : ρ.length = κ)
include hρ

theorem length_pkWord : (pkWord ρ b).length = κ + rows κ * width κ := by
  simp [pkWord, hρ]

theorem take_pkWord : (pkWord ρ b).take κ = ρ := by
  simp [pkWord, ← hρ]

theorem drop_pkWord : (pkWord ρ b).drop κ = vecWord b := by
  simp [pkWord, ← hρ]

/-- Encryption reads the public key from its input. -/
theorem enc_read_pk :
    (List.range (κ + rows κ * width κ)).map (fun k =>
      (chunks (2 * κ + 2 * (κ + rows κ * width κ) + 5) 1
        (encodeTuple [input κ, pkWord ρ b, [μ]])).toArray[2 * κ + 2 + 2 * k]!) =
      bitsToNats (pkWord ρ b) := by
  have hl := length_pkWord b hρ
  have := read_frame (frameBits (input κ)) (pkWord ρ b) (frameBits [μ] ++ [])
    (2 * κ + 2 * (κ + rows κ * width κ) + 5) (2 * κ + 2)
    (by simp [hl, length_input]; ring) (by simp [length_input])
  rw [hl] at this
  rw [encodeTuple_three]
  exact this

/-- Encryption reads the message from its input. -/
theorem enc_read_mu :
    (List.range 1).map (fun k => (chunks (2 * κ + 2 * (κ + rows κ * width κ) + 5) 1
      (encodeTuple [input κ, pkWord ρ b, [μ]])).toArray[2 * κ + 2 * (κ + rows κ * width κ) + 3 + k]!) =
      [μ.toNat] := by
  have hl := length_pkWord b hρ
  have := read_frame_bit (frameBits (input κ) ++ frameBits (pkWord ρ b)) [] μ
    (2 * κ + 2 * (κ + rows κ * width κ) + 5) (2 * κ + 2 * (κ + rows κ * width κ) + 3)
    (by simp [hl, length_input]; ring) (by simp [hl, length_input]; ring)
  rw [encodeTuple_three, ← List.append_assoc]
  exact this

end Enc

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
theorem encSpec : EncSpec := by
  intro κ σ O s₀ ρ b μ hρ
  have hP : 0 < κ + rows κ * width κ := by
    have : 0 < rows κ := by simp [rows]
    have : 0 < width κ := by simp [width]
    positivity
  have hs : 2 * κ + 2 + 2 * (κ + rows κ * width κ) ≤
      2 * κ + 2 * (κ + rows κ * width κ) + 5 := by omega
  have hs2 : 2 * κ + 2 * (κ + rows κ * width κ) + 3 + 1 ≤
      2 * κ + 2 * (κ + rows κ * width κ) + 5 := by omega
  simp only [prog, Program.runWith, Program.runOracle, algorithm?_enc, Implementation.run, body_enc,
    ↓all_decide_lt]
  simp only [encAlg, encBody]
  regev_run [hP, hs]
  rw [run_parallel_copy]
  rotate_left
  all_goals try (simp [Size.eval, buffer?_eq, regev_buffers, hP, hs, List.lookup]; done)
  regev_run [hP, hs, hs2, enc_read_pk b μ hρ, enc_read_mu b μ hρ, take_bitsToNats, drop_bitsToNats,
    take_pkWord b hρ, drop_pkWord b hρ, length_vecWord, natsToBits_bitsToNats, chunks_vecWord,
    wordOf_single, flatMap_bitsBE_one_bitsToNats, length_pkWord b hρ, mod_two_pow_lt]
  simp only [OptionT.run_bind_lift, OptionT.run_pure, bind_assoc, pure_bind]
  simp only [ProbOracleComp.runWith_bind, runWith_queryW, ProbOracleComp.runWith_pure,
    ProbOracleComp.runWith_sample, eval_coins_unif, PMF.bind_map, Function.comp_def]
  simp only [Function.comp_def, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun r => ?_)
  refine congrArg _ (funext fun c => ?_)
  have hu : ∀ (K v : ℕ), unchunk K [v] = Component.bitsBE K v := fun K v => by simp [unchunk]
  simp only [tmatVec_entries, maskDot_entry, ← vecWord_eq_unchunk, hu, ctWord, zword,
    Regev.Math.encrypt, Regev.Math.shift, Regev.Math.mask, fit_bitsToNats (length_vecWord _),
    fit_bitsToNats (length_bitsBE _ _), bitsToNats_append, List.map_cons, List.map_nil,
    List.zipWith_cons_cons, List.zipWith_nil_left, wordOf_single, flatMap_bitsBE_one_bitsToNats,
    encodeTuple_cons, encodeTuple_nil]
  rw [fit_bitsToNats (by simp), natsToBits_bitsToNats, List.append_nil]

/-! ### Decryption -/

section Dec

variable {κ : ℕ} (s : Vec (dim κ) (width κ)) (c : Cipher (dim κ) (width κ))

theorem length_ctWord : (ctWord c).length = dim κ * width κ + width κ := by
  simp [ctWord, zword]

theorem take_ctWord : (ctWord c).take (dim κ * width κ) = vecWord c.1 := by
  simp only [ctWord]
  exact List.take_left' (length_vecWord c.1)

theorem drop_ctWord : (ctWord c).drop (dim κ * width κ) = zword (width κ) c.2 := by
  simp only [ctWord]
  exact List.drop_left' (length_vecWord c.1)

/-- Decryption reads the secret key from its input. -/
theorem dec_read_sk :
    (List.range (dim κ * width κ)).map (fun k =>
      (chunks (2 * κ + 2 * (dim κ * width κ) + 2 * (dim κ * width κ + width κ) + 3) 1
        (encodeTuple [input κ, vecWord s, ctWord c])).toArray[2 * κ + 2 + 2 * k]!) =
      bitsToNats (vecWord s) := by
  have hl : (vecWord s).length = dim κ * width κ := length_vecWord s
  have := read_frame (frameBits (input κ)) (vecWord s) (frameBits (ctWord c) ++ [])
    (2 * κ + 2 * (dim κ * width κ) + 2 * (dim κ * width κ + width κ) + 3) (2 * κ + 2)
    (by simp [hl, length_input, length_ctWord]; ring) (by simp [length_input])
  rw [hl] at this
  rw [encodeTuple_three]
  exact this

/-- Decryption reads the ciphertext from its input. -/
theorem dec_read_ct :
    (List.range (dim κ * width κ + width κ)).map (fun k =>
      (chunks (2 * κ + 2 * (dim κ * width κ) + 2 * (dim κ * width κ + width κ) + 3) 1
        (encodeTuple [input κ, vecWord s, ctWord c])).toArray[2 * κ + 2 * (dim κ * width κ) + 3 + 2 * k]!) =
      bitsToNats (ctWord c) := by
  have hl : (vecWord s).length = dim κ * width κ := length_vecWord s
  have hc := length_ctWord c
  have := read_frame (frameBits (input κ) ++ frameBits (vecWord s)) (ctWord c) []
    (2 * κ + 2 * (dim κ * width κ) + 2 * (dim κ * width κ + width κ) + 3)
    (2 * κ + 2 * (dim κ * width κ) + 3)
    (by simp [hl, length_input, hc]; ring) (by simp [hl, length_input]; ring)
  rw [hc] at this
  rw [encodeTuple_three, ← List.append_assoc]
  exact this

end Dec

theorem chunks_one_zword (K : ℕ) (x : Zq K) : chunks 1 K (zword K x) = [x.val] := by
  have := chunks_unchunk 1 K [x.val] rfl (by simpa using val_lt_two_pow x)
  simpa [unchunk, zword] using this

@[simp] theorem length_zword (K : ℕ) (x : Zq K) : (zword K x).length = K := by
  simp [zword]

theorem natsToBits_toNat (b : Bool) : natsToBits [b.toNat] = [b] := by
  cases b <;> rfl

/-- The bit `Decrypt` computes is the decryption. -/
theorem decrypt_entry {n K : ℕ} (s : Vec n K) (c : Cipher n K) :
    ((c.2.val + (2 ^ K - (sumRange n fun j =>
        ((List.ofFn s).map ZMod.val).getD j 0 * ((List.ofFn c.1).map ZMod.val).getD j 0) % 2 ^ K) +
        2 ^ K / 4) % 2 ^ K).testBit (K - 1) = Regev.Math.decrypt s c := by
  rw [Regev.Math.decrypt]
  congr 1
  rw [← ZMod.val_natCast (n := 2 ^ K)]
  congr 1
  have hle : (sumRange n fun j => ((List.ofFn s).map ZMod.val).getD j 0 *
      ((List.ofFn c.1).map ZMod.val).getD j 0) % 2 ^ K ≤ 2 ^ K := (Nat.mod_lt _ (by positivity)).le
  have h0 : (2 : Zq K) ^ K = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ K)
  push_cast [Nat.cast_sub hle]
  rw [h0, ZMod.natCast_mod, sumRange_eq]
  push_cast
  rw [Finset.sum_range]
  simp only [Regev.Math.quarter, dotProduct, ZMod.natCast_zmod_val]
  have : ∑ j : Fin n, (((List.ofFn s).map ZMod.val).getD j 0 : Zq K) *
      (((List.ofFn c.1).map ZMod.val).getD j 0 : Zq K) = ∑ j, s j * c.1 j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [getD_map_val_ofFn s j j.isLt, getD_map_val_ofFn c.1 j j.isLt, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  rw [this]
  ring

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
theorem decSpec : DecSpec := by
  intro κ σ O s₀ s c
  have hS : 0 < dim κ * width κ := by
    have : 0 < dim κ := by simp [dim]
    have : 0 < width κ := by simp [width]
    positivity
  have hC : 0 < dim κ * width κ + width κ := by omega
  have hs1 : 2 * κ + 2 + 2 * (dim κ * width κ) ≤
      2 * κ + 2 * (dim κ * width κ) + 2 * (dim κ * width κ + width κ) + 3 := by omega
  have hs2 : 2 * κ + 2 * (dim κ * width κ) + 3 + 2 * (dim κ * width κ + width κ) ≤
      2 * κ + 2 * (dim κ * width κ) + 2 * (dim κ * width κ + width κ) + 3 := by omega
  simp only [prog, Program.runWith, Program.runOracle, algorithm?_dec, Implementation.run, body_dec,
    ↓all_decide_lt]
  simp only [decAlg, decBody, skWord]
  regev_run [hS, hC, hs1, hs2]
  rw [run_parallel_copy]
  rotate_left
  all_goals try (simp [Size.eval, bindVar, buffer?_eq, regev_buffers, hS, hC, hs1, hs2, List.lookup]; done)
  regev_run [hS, hC, hs1, hs2, dec_read_sk s c]
  rw [run_parallel_copy]
  rotate_left
  all_goals try (simp [Size.eval, bindVar, buffer?_eq, regev_buffers, hS, hC, hs1, hs2, Store.put, List.lookup]; done)
  regev_run [hS, hC, hs1, hs2, dec_read_sk s c, dec_read_ct s c, take_bitsToNats, drop_bitsToNats,
    take_ctWord c, drop_ctWord c, length_vecWord, natsToBits_bitsToNats, chunks_vecWord,
    length_ctWord c, chunks_one_zword, mod_two_pow_lt, length_zword]
  have hfit : ∀ x : ℕ, fit 1 [x] = [x] := fun x => fit_of_length rfl
  simp only [decrypt_entry, hfit, natsToBits_toNat, OptionT.run_pure, pure_bind,
    ProbOracleComp.runWith_pure, List.map_cons, List.map_nil, List.append_nil,
    List.zipWith_cons_cons, List.zipWith_nil_left, wordOf_single, flatMap_bitsBE_one_bitsToNats,
    encodeTuple_cons, encodeTuple_nil]

end SigabaNeo.Lattices.PKE.Regev
