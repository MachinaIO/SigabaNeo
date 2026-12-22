import PE.ExpLUT.Practical.CircuitUniformLimits

/-! Sizes for the statically compiled blocks, including the tester code.
The iteration count enters the request only through a unary field. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Batch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
open ExpLUTSaved.Recipe (Body Table Source Step)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

open Cslib.Probability FinitePE BlockSampler PreimageSampling Compact
open ExpLUTSaved.Uniform.KeyNet (InputData)
open ExpLUTSaved.KeyNet (input)

open Macro
open ExpLUTSaved.KeyNet (work bodyCost)
local notation "cn" => PolyCost.const

theorem static_length {x : Image} {s : Stage} (ok : x.Realizes s) :
    (encCall (single x)).length ≤ limit (x.coins+x.inputs+x.budget+x.file.outputs.length+1) 0 := by
  obtain ⟨u,b,rfl,h⟩ := ok
  simp only [single,Image.build,h.outputs]
  exact single_limit (small_file h)

theorem limit_poly {x r : ℕ → ℕ} {d e : ℕ} (a : PolyCost x d) (b : PolyCost r e) :
    PolyCost (fun i => limit (x i) (r i)) (max (2*d) e) := by
  have f := ((cn 4).mul ((cn 6).mul a)).add (cn 66)
  exact ((((((cn 100).mul a).mul f).add ((cn 100).mul a)).add (cn 100)).add b).weaken
    (by simp; omega)

theorem static_poly {X : ℕ → Image} {S : ℕ → Stage} {d : ℕ} (h : Image.Growth X d)
    (v : ∀ i, (X i).Realizes (S i)) :
    PolyCost (fun i => (encCall (single (X i))).length) (2*d) :=
  ((limit_poly ((((h.coins.add h.inputs).add h.budget).add h.outputs).add (cn 1))
    (cn 0)).weaken (by simp)).mono (fun i => static_length (v i))

variable {p : Params} {J : InputData p} {f : BlockSampler.Factors}
  (h : FinitePE.Fits p) (a : Extension.Profile) (z : Initialized J.profile f)

def iSize (h : FinitePE.Fits p) (a : Extension.Profile) (k : ℕ) :=
  Indexed.size p+Indexed.front p+(input h).bits+
  Extension.slots p*KeyNet.Indexed.slotCost p (KeyNet.Indexed.span a)+
  work h (KeyNet.Indexed.work p k a 0)+(keyCode h).bits+1

def rSize (h : FinitePE.Fits p) (a : Extension.Profile) (k : ℕ) :=
  Rows.size p+Rows.gap p+(input h).bits+Rows.budget h a k+
  work h (KeyNet.Indexed.retryWork p k a 1)+(keyCode h).bits+1

def zSize (h : FinitePE.Fits p) (a : Extension.Profile) (k : ℕ) :=
  ColumnRetry.allocation p 0+(input h).bits+
  work h (KeyNet.Indexed.retryWork p k a 0)+(keyCode h).bits+1

def cSize (h : FinitePE.Fits p) (g : BlockSampler.Factors) (k : ℕ) :=
  keyBits p+(input h).bits+work h (bodyCost p k g)+(keyCode h).bits+1

theorem iLoc (i : Fin (Indexed.size p)) :
    norm (Indexed.coeffs p i) ≤ Indexed.size p+Indexed.front p := by
  have e := Indexed.size_eq (p := p)
  unfold Indexed.coeffs
  split <;> simp [Macro.norm,addr] <;> omega

theorem rLoc (i : Fin (Rows.size p)) :
    norm (Rows.coeffs p i) ≤ Rows.size p+Rows.gap p := by
  unfold Rows.coeffs
  split
  · simp [Macro.norm,addr]; omega
  split
  · rename_i l b
    have e := Rows.row_lt (not_lt.mp l) b
    have u := Nat.mul_le_mul_right (columnBits p) e
    rw [Nat.succ_mul] at u
    simp [Macro.norm,addr]
    unfold Rows.gap
    omega
  · simp [Macro.norm,addr]

set_option maxHeartbeats 140000

theorem iLen (r : ℕ) :
    (encCall (indexedCall h a z r)).length ≤ limit (iSize h a J.data.precision) r := by
  unfold indexedCall Indexed.program iSize
  refine batch_limit (p := (Indexed.probes h a (input h).bits).test) (k := Indexed.tail h a z)
    (m := Indexed.size p) (n := (input h).bits) (b := Indexed.front p) (r := r)
    (u := Extension.slots p*KeyNet.Indexed.slotCost p (KeyNet.Indexed.span a))
    (w := work h (KeyNet.Indexed.work p J.data.precision a 0)) (v := (keyCode h).bits)
    (d := Indexed.coeffs p) (probe_size _) ?_ (iLoc (p := p))
  let v := KeyNet.widths h z
  unfold Indexed.tail
  have e := small_file (KeyNet.Indexed.indexed_valid h v.1 v.2 z a 0)
  exact e

theorem rLen (r : ℕ) :
    (encCall (Rows.program h a z,r)).length ≤ limit (rSize h a J.data.precision) r := by
  unfold Rows.program rSize
  refine batch_limit (p := Rows.tester h a z) (k := Rows.tail h a z 1)
    (m := Rows.size p) (n := (input h).bits) (b := Rows.gap p) (r := r)
    (u := Rows.budget h a J.data.precision)
    (w := work h (KeyNet.Indexed.retryWork p J.data.precision a 1)) (v := (keyCode h).bits)
    (d := Rows.coeffs p) ?_ ?_ (rLoc (p := p))
  · exact probe_size (Rows.probes h a z)
  let v := KeyNet.widths h z
  unfold Rows.tail
  have e := small_file (KeyNet.Indexed.retry_valid h v.1 v.2 z a 1)
  exact e

theorem zLen :
    (encCall (emptyBook h a z,0)).length ≤ limit (zSize h a J.data.precision) 0 := by
  unfold emptyBook zSize
  refine single_limit (k := Rows.tail h a z 0) (m := ColumnRetry.allocation p 0)
    (n := (input h).bits) (u := work h (KeyNet.Indexed.retryWork p J.data.precision a 0))
    (v := (keyCode h).bits) ?_
  let v := KeyNet.widths h z
  unfold Rows.tail
  have e := small_file (KeyNet.Indexed.retry_valid h v.1 v.2 z a 0)
  exact e

theorem cLen (g : BlockSampler.Factors) :
    (encCall (classic h z g)).length ≤ limit (cSize h g J.data.precision) 0 := by
  let v := KeyNet.widths h z
  unfold classic single cSize
  dsimp only [Image.build]
  refine single_limit (k := Kernel.of (KeyNet.classicalFile h z g v.1 v.2)) (m := keyBits p)
    (n := (input h).bits) (u := work h (bodyCost p J.data.precision g))
    (v := (keyCode h).bits) ?_
  have e := small_file (KeyNet.classical_valid h z g v.1 v.2)
  exact e

end ExpLUTSaved.Uniform.Batch
