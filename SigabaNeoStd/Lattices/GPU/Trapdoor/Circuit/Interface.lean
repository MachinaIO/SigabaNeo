import SigabaNeoStd.Circuit.Unsigned.Random
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Host
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Sample

/-! # Fixed ports and all-tape specifications for the two runtime samplers -/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open SigabaNeo.Fixed SigabaNeo.Hardware Driver

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

def blank : Bank := fun _ _ => 0

/-- The lower bytes of the result are the device record. The host
status, proposal count and refinement count occupy the high 128 bits. -/
def resultWidth (n : ℕ) : Width := ⟨128+8*n,by omega⟩

def resultEnv {n : ℕ} (r : Driver.Result n) : Env [.uint (resultWidth n)] :=
  .cons ⟨r.encode⟩ .nil

theorem resultEnv_injective {n : ℕ} : Function.Injective (resultEnv (n:=n)) := by
  intro x y h
  exact Driver.Result.encode_injective (congrArg (fun z => (z.get .here).data) h)

def keyWidth (s : Shape) : Width :=
  ⟨8*s.keyBytes,by unfold Shape.keyBytes; omega⟩

def targetWidth {s : Shape} (v : s.Valid) : Width :=
  ⟨8*s.targetBytes,Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (by decide) v.towers.1) v.n_pos)⟩

def keyCoins (s : Shape) := 8*s.keyWords
def sampleCoins (s : Shape) := 8*s.sampleWords

def keyOutcome (s : Shape) (initial : Bank) (r : BitVec (8*keyCoins s)) :=
  Key.generate s (pool s .key) initial (Driver.bytes r)

def sampleOutcome (s : Shape) (initial : Bank) (x : BitVec (8*s.keyBytes))
    (y : BitVec (8*s.targetBytes)) (r : BitVec (8*sampleCoins s)) :=
  (Sampler.sample s (Driver.bytes r) (Driver.input (s:=s) initial x y)).value (pool s .sample)

variable {s : Shape} (v : s.Valid)

include v in
private theorem sample_pos : 0 < 8*sampleCoins s :=
  Nat.mul_pos (by decide) (Nat.mul_pos (by decide) v.sample_pos)

/-- Public transform schedule with a single random tape and a shared Gram matrix. -/
def trapdoorSample (initial : Bank := blank) : Subcircuit [] [.uint (resultWidth s.keyBytes)] :=
  Unsigned.fromTape ⟨"TrapdoorSample",by decide⟩ (resultWidth s.keyBytes) (8*keyCoins s)
    (NAND.KeyPlan.generate (pool s .key) initial v (Unsigned.coins _))

private def preimageNet (initial : Bank) :=
  let a := keyWidth s
  let b := targetWidth v
  let n := 8*sampleCoins s
  NAND.SamplePlan.generate v initial (Unsigned.randomLeft a b n) (Unsigned.randomRight a b n)
    (Unsigned.randomTape a b n)

/-- Both input ports admit all bit strings, including malformed keys
and unreduced target residues. -/
def preimageSample (initial : Bank := blank) :
    Subcircuit [.uint (keyWidth s),.uint (targetWidth v)] [.uint (resultWidth s.outBytes)] :=
  Unsigned.fromPair ⟨"PreimageSample",by decide⟩
    (keyWidth s) (targetWidth v) (resultWidth s.outBytes) (8*sampleCoins s)
    (sample_pos v) (preimageNet v initial)

variable (initial : Bank)

theorem trapdoorSample_coins : (trapdoorSample v initial).circuit.coins = 8*keyCoins s :=
  Unsigned.fromTape_coins (out:=resultWidth s.keyBytes) _ _

theorem preimageSample_coins : (preimageSample v initial).circuit.coins = 8*sampleCoins s :=
  Unsigned.fromPair_coins (a:=keyWidth s) (b:=targetWidth v) (out:=resultWidth s.outBytes)
    _ (sample_pos v) (preimageNet v initial)

theorem trapdoorSample_refines :
    (trapdoorSample v initial).Refines (fun _ r =>
      resultEnv (keyOutcome s initial (r.cast (trapdoorSample_coins v initial)))) := by
  intro x r
  symm
  refine (Unsigned.fromTape_run (out:=resultWidth s.keyBytes)
    ⟨"TrapdoorSample",by decide⟩
    (NAND.KeyPlan.generate (pool s .key) initial v (Unsigned.coins (8*keyCoins s))) x r).trans ?_
  exact congrArg (fun a : BitVec (128+8*s.keyBytes) => (.cons ⟨a⟩ .nil :
      Env [.uint (resultWidth s.keyBytes)]))
    (NAND.KeyPlan.generate_eq (pool s .key) initial v (Unsigned.coins (8*keyCoins s))
      (r.cast (trapdoorSample_coins v initial)))

theorem preimageSample_refines :
    (preimageSample v initial).Refines (fun x r =>
      resultEnv (sampleOutcome s initial (x.get .here).data (x.get (.prev .here)).data
        (r.cast (preimageSample_coins v initial)))) := by
  intro x r
  symm
  refine (Unsigned.fromPair_run (a:=keyWidth s) (b:=targetWidth v)
    (out:=resultWidth s.outBytes) ⟨"PreimageSample",by decide⟩ (sample_pos v)
    (preimageNet v initial) x r).trans ?_
  let a := keyWidth s
  let b := targetWidth v
  let n := 8*sampleCoins s
  exact congrArg (fun z : BitVec (128+8*s.outBytes) => (.cons ⟨z⟩ .nil :
      Env [.uint (resultWidth s.outBytes)]))
    (NAND.SamplePlan.generate_eq v initial (Unsigned.randomLeft a b n) (Unsigned.randomRight a b n)
      (Unsigned.randomTape a b n) ((x.get .here).data,(x.get (.prev .here)).data,
        r.cast (preimageSample_coins v initial)))

end SigabaNeo.Lattices.GPU.Trapdoor
