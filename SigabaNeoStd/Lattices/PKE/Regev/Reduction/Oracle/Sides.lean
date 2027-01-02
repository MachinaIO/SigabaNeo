import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Oracle.Challenge
import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Oracle.Read

/-!
# The replaced oracle nodes: both sides of an oracle node

The run of an oracle node of the adversary (`run_A_ch`, `run_A_bad`) and of its replacement in the
reduction (`run_B_ch`, `run_B_bad`), split at the reads of the input regions (`rdA`); the bound on
the query word (`wordOf_le`, `qBound_lt`); and the end of every answer, where clearing the scratch
buffers restores the encoding of the new state (`run_fin`).
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace SigabaNeo.Lattices.PKE.Regev.Red.OracleProof

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Ports SigabaNeo.Circuit.OracleXf

open SigabaNeo.Circuit Cslib
open Regev.Math (Public rows dim width matrixBits)

variable (C : Consts)

/-- The names of the scratch buffers. -/
def scrNames : List String := (scratch C).map (·.name)

/-- The contents `F` agree with those of the state `st` outside the scratch buffers. -/
def Agree (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ)
    (F : String → List ℕ) (st : SimState) : Prop :=
  ∀ b ∈ ownNames C, b ∉ scrNames C → F b = fE C p ρ il st b

theorem fE_scratch (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ)
    (st : SimState) : ∀ b ∈ scrNames C, fE C p ρ il st b = List.replicate (ownL C b) 0 := by
  intro b hb
  simp only [scrNames, scratch, cbuf, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> simp [fE, ownVal]

theorem E_of_agree (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ)
    (F : String → List ℕ) (st : SimState) (h : Agree C p ρ il F st) :
    Eg C (zeroS C F) = E C p ρ il st := by
  rw [E_eq]
  apply Eg_congr
  intro b hb
  by_cases hs : b ∈ scrNames C
  · rw [zeroS, if_pos (show b ∈ (scratch C).map (·.name) from hs), fE_scratch C p ρ il st b hs]
  · rw [zeroS, if_neg (show b ∉ (scratch C).map (·.name) from hs), h b hb hs]

theorem agree_lUpd (A : Implementation) (kA : ℕ) (env : String → ℕ)
    (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ)
    (F : String → List ℕ) (st : SimState) (outs : List (Ref × Size)) (ans : List Bool)
    (h : Agree C p ρ il F st) : Agree C p ρ il (lUpd C A kA env F outs ans) st := by
  intro b hb hs
  unfold lUpd
  split
  · exact h b hb hs
  · have : b ≠ "r.l" := by rintro rfl; exact hs (by simp [scrNames, scratch, cbuf])
    rw [Function.update_apply, if_neg this, h b hb hs]

theorem scratchLen_lUpd (A : Implementation) (kA : ℕ) (env : String → ℕ)
    (F : String → List ℕ) (outs : List (Ref × Size)) (ans : List Bool)
    (h : ScratchLen C F) : ScratchLen C (lUpd C A kA env F outs ans) := by
  intro b hb
  unfold lUpd
  split
  · exact h b hb
  · rw [Function.update_apply]
    split
    · rename_i hn
      simp only [scratch, cbuf, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> simp_all [Size.eval]
    · exact h b hb

theorem run_fin (A : Implementation) (kA : ℕ) (a : Algorithm) (env : String → ℕ)
    (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ)
    (F : String → List ℕ) (st : SimState) (s : Store) (outs : List (Ref × Size)) (ans : List Bool)
    (hS : ScratchLen C F) (hZ : F "r.Z" = List.replicate C.Z 0) (hag : Agree C p ρ il F st) :
    ((WR A kA env outs s ans >>= fun s' => pure (Eg C (lUpd C A kA env F outs ans) ++
      s'.prefixed ap)) >>= fun s1 => Node.run (rcircuit C A kA a) kA HB (clear C) env s1) =
      WR A kA env outs s ans >>= fun s' => pure (E C p ρ il st ++ s'.prefixed ap) := by
  rw [bind_assoc]
  congr 1; funext s'
  rw [pure_bind, run_clear C A kA a _ s' env (by unfold lUpd; split <;> simp [hZ])
    (scratchLen_lUpd C A kA env F outs ans hS),
    E_of_agree C p ρ il _ st (agree_lUpd C A kA env p ρ il F st outs ans hag)]

theorem liftB_eq {α : Type} (x : NB α) : liftB (St := SimState) x = (ψ (St := SimState)).f x := rfl

theorem run_oracle_A (A : Implementation) (kA : ℕ) (H : Handler NA) (o : String)
    (ins outs : List (Ref × Size)) (env : String → ℕ) (s : Store) :
    Node.run A kA H (.oracle o ins outs) env s =
      liftB (ins.mapM (rdA A kA env s)) >>= fun xs => H.oracle o xs (shOut A kA env outs) >>=
        fun ys => liftB (guardM (ys.length = outs.length) >>= fun _ =>
          (outs.zip ys).foldlM (fun s ((r, c), y) => do
            guardM (y.length = c.eval kA env)
            writeRef A kA s env r y) s) := by
  rw [Node.run_oracle, ← bind_pure (ins.mapM (rdA A kA env s)), ← reads_eq]
  simp only [liftB_eq, (ψ (St := SimState)).map_bind, (ψ (St := SimState)).map_mapM, (ψ (St := SimState)).map_readRef, (ψ (St := SimState)).map_pureM, (ψ (St := SimState)).map_guardM,
    (ψ (St := SimState)).map_foldlM, (ψ (St := SimState)).map_writeRef, bind_assoc, pure_bind]
  rfl

theorem run_A_ch (A : Implementation) (kA : ℕ) (O : Fin 5 × List Bool → StateT SimState PMF (List Bool))
    (o : String) (i : ℕ) (hi : i < 5) (ho : o.toNat? = some i)
    (ins outs : List (Ref × Size)) (env : String → ℕ) (s : Store) :
    Node.run A kA (HAof O) (.oracle o ins outs) env s =
      liftB (ins.mapM (rdA A kA env s)) >>= fun xs =>
        (OptionT.lift (O (⟨i, hi⟩, Program.wordOf xs)) : NA (List Bool)) >>= fun ans =>
          liftB (WR A kA env outs s ans) := by
  rw [run_oracle_A]
  congr 1; funext xs
  simp only [HAof, ho, dif_pos hi, bind_assoc, pure_bind]
  congr 1; funext ans
  rw [length_wordIn', shOut, List.length_map]
  simp [WR, shOut]

theorem run_A_bad (A : Implementation) (kA : ℕ) (O : Fin 5 × List Bool → StateT SimState PMF (List Bool))
    (o : String) (ho : ∀ i, o.toNat? = some i → 5 ≤ i)
    (ins outs : List (Ref × Size)) (env : String → ℕ) (s : Store) :
    Node.run A kA (HAof O) (.oracle o ins outs) env s =
      liftB (ins.mapM (rdA A kA env s)) >>= fun _ => failure := by
  rw [run_oracle_A]
  congr 1; funext xs
  have : (HAof O).oracle o xs (shOut A kA env outs) = failure := by
    simp only [HAof]
    split
    · rename_i i hi; rw [dif_neg (by have := ho i hi; omega)]
    · rfl
  rw [this, failure_bind]

theorem run_B_ch (A : Implementation) (kA : ℕ) (a : Algorithm)
    (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ) (st : SimState)
    (o : String) (i : ℕ) (hi : i < 5) (ho : o.toNat? = some i)
    (ins outs : List (Ref × Size)) (env : String → ℕ) (s : Store) :
    Node.run (rcircuit C A kA a) kA HB (top A (handle C (jv A)) (.oracle o ins outs)) env
      (encS (E C p ρ il) st s) =
      ins.mapM (rdA A kA env s) >>= fun xs =>
        Node.run (rcircuit C A kA a) kA HB (answer C (jv A) i (preOuts A outs)) env
          (Eg C (qk C (fE C p ρ il st) (Program.wordOf xs)) ++ s.prefixed ap) >>= fun s1 =>
            Node.run (rcircuit C A kA a) kA HB (clear C) env s1 := by
  show Node.run (rcircuit C A kA a) kA HB (handle C (jv A) o (preOuts A ins) (preOuts A outs)) env
    (E C p ρ il st ++ s.prefixed ap) = _
  simp only [handle, ho, if_pos hi, Node.run_seq, Node.runAll_cons, Node.runAll_nil, bind_pure]
  rw [E_eq, run_readQuery C A kA a _ s env ins (by simp [fE, ownVal, ownL, ownBuffers, scratch,
    cbuf, Size.eval]) (by simp [fE, ownVal, ownL, ownBuffers, scratch, cbuf, Size.eval]),
    bind_assoc]
  simp only [pure_bind]

theorem run_B_bad (A : Implementation) (kA : ℕ) (a : Algorithm)
    (o : String) (ho : ∀ i, o.toNat? = some i → 5 ≤ i)
    (ins outs : List (Ref × Size)) (env : String → ℕ) (s : Store) :
    Node.run (rcircuit C A kA a) kA HB (top A (handle C (jv A)) (.oracle o ins outs)) env s =
      failure := by
  show Node.run (rcircuit C A kA a) kA HB (handle C (jv A) o (preOuts A ins) (preOuts A outs)) env
    s = _
  have : handle C (jv A) o (preOuts A ins) (preOuts A outs) = .oracle o [] [] := by
    simp only [handle]
    split
    · rename_i i hi; rw [if_neg (by have := ho i hi; omega)]
    · rfl
  rw [this, Node.run_oracle]
  simp [HB]

theorem qBound_lt (A : Implementation) (kA : ℕ) (env : String → ℕ) (o : String)
    (ins outs : List (Ref × Size)) :
    qBound A kA env ins < Program.exactWork A kA (.oracle o ins outs) env := by
  simp only [Program.exactWork, leafGlue, eval_sum, List.map_map]
  cases ins with
  | nil => simp [qBound]
  | cons rc rest =>
    obtain ⟨r, c⟩ := rc
    simp only [qBound, List.cons_append, List.map_cons, List.sum_cons, Function.comp_apply,
      eval_times]
    have : ((Program.raw A).widthOf r.buf).eval kA env = widthAt A kA env r := eval_wexp A kA env r
    have h2 : ((Program.raw A).resolve c).eval kA env = c.eval kA env := rfl
    rw [this, h2]
    omega

end SigabaNeo.Lattices.PKE.Regev.Red.OracleProof
