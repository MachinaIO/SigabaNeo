import PE.ExpLUT.Practical.CircuitUniformTiming

/-! One fixed deterministic machine, clocked by input length. The input
here is an intermediate stream emitted by the typed front end. The PMF
below is over the bits of the complete gate description. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Assembler
open Cslib Turing Turing.MultiTapeTM SigabaNeo
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

open ExpLUTSaved.Recipe
variable {s : Stage} {x : Image}

theorem contract (v : x.Realizes s) :
    Paid (width x.coins x.inputs x.budget) .coins 0 (source x.file) none
      (x.coins+x.inputs+1+x.file.steps.length) (dump x.file).bits := by
  let r := width x.coins x.inputs x.budget
  have h : x.coins+x.inputs ≤ r := by unfold r width; omega
  have a := (header (Nat.le_trans (Nat.le_add_right _ _) h)).seq (inputs _ _ h)
  have b := (a.seq (rows _ _ (fresh v))).seq (lastInput x.file.guard _)
  have c := b.seq (outputs x.file.outputs _)
  simpa only [source,Dump.bits,dump,List.append_assoc,List.flatMap_cons,List.flatMap_append,
    Cmd.bits] using c

theorem initial (a : List Bool) : tm.initCfg a = cfg a (some .coins) 0 0 0 [] := by
  apply Cfg.ext <;> try rfl
  · funext i j
    change none = marks 0 j
    simp [marks]

def clock (length : ℕ) := length * (2*length + 50)

theorem within (v : x.Realizes s) {T : ℕ}
    (h : (source x.file).length * (2*width x.coins x.inputs x.budget+50) ≤ T) :
    let f := source x.file
    let a := tm.runFrom (tm.initCfg f) T
    a.state = none ∧ a.output = (dump x.file).bits := by
  obtain ⟨t,e,k⟩ := contract v
  have b := e (source x.file) [] [] 0 (by simp)
  rw [Nat.cast_zero,←initial] at b
  dsimp only
  rw [runFrom_eq_of_halt _ _ (k.trans h) (by rw [b]; rfl),b]
  exact ⟨rfl,rfl⟩

theorem clock_ok (v : x.Realizes s) {L : ℕ} (h : (source x.file).length ≤ L) :
    (tm.runFrom (tm.initCfg (source x.file)) (clock L)).output = (dump x.file).bits := by
  have hr : width x.coins x.inputs x.budget ≤ L := by
    simp only [source,List.length_append,unary_length] at h
    omega
  exact (within v (T := clock L) (Nat.mul_le_mul h (by omega))).2

/-- The only variation is the clock. The library constructor renumbers
the finite state type of the explicit transition function by an equivalence. -/
noncomputable def machine (L : ℕ) : Machine := Machine.ofTM tm (clock L)

theorem deterministic (L : ℕ) : (machine L).Deterministic := Machine.deterministic_ofTM _ _

theorem run (v : x.Realizes s) {L : ℕ} (h : (source x.file).length ≤ L) :
    (machine L).run (source x.file) = PMF.pure (dump x.file).bits := by
  rw [machine,Machine.run_ofTM,clock_ok v h]

theorem cost (L : ℕ) :
    (machine L).cost = clock L + 6 * Nat.card Q * 3 * Machine.entryBits 1 (Nat.card Q) 0 := by
  simp [machine,Machine.ofTM,Machine.cost,Machine.descLen]

theorem run_decoded (v : x.Realizes s) {L : ℕ} (h : (source x.file).length ≤ L) :
    PMF.map decode ((machine L).run (source x.file)) = PMF.pure (dump x.file) := by
  rw [run v h,PMF.pure_map,decode_bits]

theorem replay_gates (v : x.Realizes s) {L : ℕ} (h : (source x.file).length ≤ L)
    (a w : List Bool) (e : w.length = s.coinCount) :
    PMF.map (fun bits => CoinLoader.Gates.eval a (decode bits).gates w)
      ((machine L).run (source x.file)) = PMF.pure (s.eval a w) := by
  rw [run v h,PMF.pure_map]
  rw [decode_bits,dump_gates]
  exact congrArg PMF.pure (v.eval a w e)

end ExpLUTSaved.Uniform.Assembler
