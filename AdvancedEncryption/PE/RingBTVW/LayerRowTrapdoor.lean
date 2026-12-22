import PE.RingBTVW.LayerRowKeySampler
import PE.RingBTVW.LayerCipherMachine

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids

open SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Tape
open Tape.ValVM Tape.Prog Fresh Matrix Family PE.BranchingProgram

/-- Extract the simulated short row stored after the two public GSW rows. -/
def shortRowProgram (N K : ℕ) : Tape.Prog 256 :=
  let src := tWd OUTW
  .seq gswProgram (.seq (tailsP src (lenA N K (K+1) 2))
    (.seq (clr 0) (appendP 0 src (lenA N K (K+1) 1))))

theorem shortRow_run {S n N K : ℕ} (e : RegisterExecution S n) (hk : 2^K < 2^(K+1))
    (Ψ : Input n → Matrix (Fin 2) (Fresh.Col (K+1)) (Rq N K))
    (C : Input n → Matrix (Fin 1) (Fresh.Col (K+1)) (Rq N K)) (x : Input n → Rq N K) :
    (shortRowProgram N K).run (gswJointStore e Ψ C x) 0 =
      rowW N K (K+1) (slpEnc (gswB N K (K+1) hk.le) Ψ x C e.predicate.1 e.predicate.2) := by
  have ne : (0 : Fin 256) ≠ tWd OUTW := by decide
  simp only [shortRowProgram,run_seq,run_tailsP,run_clear,run_appendP ne,Function.update_self,
    Function.update_of_ne ne,Function.update_of_ne ne.symm,List.nil_append,gswJointStore_eval e hk]
  unfold cipherWire simWords jointW
  rw [List.append_assoc,← RingBTVW.Algo.length_colsW' 2, List.drop_left,← RingBTVW.Algo.length_colsW' 1,List.take_left]
  rfl

/-- Both register evaluations and their row sum on the two initialized tape banks. -/
def trapdoorRowProgram (N K : ℕ) := addRegisterRows N K (shortRowProgram N K)

set_option backward.isDefEq.respectTransparency false in
theorem trapdoorRow_run {S n N K d : ℕ} (e : RegisterExecution S n)
    (hN : 0 < N) (hk : 2^K < 2^(K+1))
    (pk : MPK (paramsAt (N := N) n hk) (Fin d) (TrapCol (K+1)))
    (x : Input n → Bool) (Rm : Input n → Matrix (Fin d) (Fresh.Col (K+1)) (Rq N K))
    (W : Input n × BI N (K+1) → Matrix (Fin d) (Fresh.Col (K+1)) (Rq N K))
    (Ψ : Input n → Matrix (Fin 2) (Fresh.Col (K+1)) (Rq N K)) (i : Fin d) :
    let z := bitsOf (paramsAt (N := N) n hk) Ψ
    let b := bggStore e pk.Bj (fun a => SigabaNeo.Lattices.rowOf (W a) i) z
    let g := gswJointStore e Ψ (fun a => SigabaNeo.Lattices.rowOf (Rm a) i) (fun a => bitR (R := Rq N K) (x a))
    (trapdoorRowProgram N K).run (cipherMachineStore N K b g) 0 =
      rowW N K (K+1) (SigabaNeo.Lattices.rowOf (simKeyMat (S := paramsAt n hk) Rm x W Ψ pk.Bj e.predicate) i) := by
  intro z b g
  have hb := bggStore_eval e hN hk pk.Bj (fun a => SigabaNeo.Lattices.rowOf (W a) i) z
  have hg := shortRow_run e hk Ψ (fun a => SigabaNeo.Lattices.rowOf (Rm a) i) (fun a => bitR (R := Rq N K) (x a))
  rw [trapdoorRowProgram,addRegisterRows_run]
  · rw [hb,hg]
    unfold simKeyMat
    rw [rowOf_add]
    have rs (M : _ → Matrix (Fin d) (Fresh.Col (K+1)) (Rq N K)) :
        SigabaNeo.Lattices.rowOf (∑ j : (paramsAt (N := N) n hk).rowBits.Index, M j) i = ∑ j, SigabaNeo.Lattices.rowOf (M j) i := by
      ext a c
      simp [SigabaNeo.Lattices.rowOf,Matrix.sum_apply]
    rw [rs]
    change _ = rowW _ _ _ (_ + SigabaNeo.Lattices.rowOf (evalSim _ Ψ _ Rm (e.predicate.1.circuit e.predicate.2)) i)
    rw [evalSim_circuit]
    simp only [rowOf_mul,rowOf_slpSim]
    unfold rowW
    rw [matAddW_enc]
    rfl
  · rw [hb]; simp [rowW,length_matW,Nat.mul_assoc]
  · rw [hg]; simp [rowW,length_matW,Nat.mul_assoc]

theorem pack_rows {N K k d : ℕ} (A : Matrix (Fin d) (Fresh.Col k) (Rq N K)) :
    (List.finRange d).flatMap (fun i => rowW N K k (SigabaNeo.Lattices.rowOf A i)) = colsW N K k d A := by
  have row (i : Fin d) : rowW N K k (SigabaNeo.Lattices.rowOf A i) =
      ((Enum.list (α := Fresh.Col k)).map (A i)).flatMap (ringEnc N K).enc := by
    change colsW N K k 1 _ = _
    rw [← RingBTVW.Prog.matEnc_cols]
    change ((List.finRange 1).map _).flatMap _ = _
    rw [show List.finRange 1 = [0] by decide]
    exact List.append_nil _
  simp only [row,← RingBTVW.Prog.matEnc_cols]
  change _ = ((List.finRange d).map (fun i => A i)).flatMap _
  rw [List.flatMap_map]
  rfl

/-- The serialized matrix supplied to tape two uses exactly the row order of
the key sampler, for every decoded (including malformed) register program. -/
noncomputable def simulatedMatrixWord (S t : ℕ) (v : KeyWitness S t)
    (pk : MPK (ringAt (parameterIndex S (t+1)) (t+1)) (Fin (columns (parameterIndex S (t+1))))
      (TrapCol (digits (parameterIndex S (t+1))))) (w : List Bool) :=
  let n := t+1
  let m := parameterIndex S n
  let e := RegisterExecution.decoded S n w
  let z := bitsOf (ringAt m n) v.Ψ
  (List.finRange (columns m)).flatMap fun i =>
    (trapdoorRowProgram (degree m) (modulusBits m)).run (cipherMachineStore (degree m) (modulusBits m)
      (bggStore e pk.Bj (fun a => SigabaNeo.Lattices.rowOf (v.W a) i) z)
      (gswJointStore e v.Ψ (fun a => SigabaNeo.Lattices.rowOf (v.Rm a) i)
        (fun a => bitR (R := Rq (degree m) (modulusBits m)) (inputBits v.attributeBits a)))) 0

theorem simulatedMatrixWord_eq (S t : ℕ) (v : KeyWitness S t) (pk) (w : List Bool) :
    let n := t+1
    let m := parameterIndex S n
    let f := (RegisterExecution.decoded S n w).predicate
    simulatedMatrixWord S t v pk w = colsW (degree m) (modulusBits m) (digits m) (columns m)
      (simKeyMat (S := ringAt m n) v.Rm (inputBits v.attributeBits) v.W v.Ψ pk.Bj f) := by
  intro n m f
  unfold simulatedMatrixWord
  rw [← pack_rows]
  apply List.flatMap_congr
  intro i _
  exact trapdoorRow_run _ (Nat.two_pow_pos _) (digit_capacity m) pk _ _ _ _ i

/-- Feeding the computed row words to the proposal gives the exact oracle answer. -/
theorem computed_key_answer (S t : ℕ) (v : KeyWitness S t) (pk) (w : List Bool)
    (fits : w.length ≤ predicateBound S (t+1)) :
    let n := t+1
    let m := parameterIndex S n
    let c := config m (predicateBound S n)
    let pub := (publicCodec n (digit_capacity m) c).enc pk
    let s := simTryStore (degree m) (modulusBits m) (digits m) c.d pub.length (tryConfig m)
      pub (simulatedMatrixWord S t v pk w)
    ProgKey.keyTrySimCoinsP.law s = (v.rawAnswer pk w).map (Function.update s 0) := by
  have word := simulatedMatrixWord_eq S t v pk w
  dsimp only at word ⊢
  rw [word]
  exact sampled_key_answer S t v pk w fits

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids
