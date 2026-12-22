import PE.ExpLUT.Practical.CircuitUniformSwitchCompiler

/-! The serialized output identifies every transition, the initial state
and the common clock. Loading it needs no additional program inputs. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Switch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

open Turing.MultiTapeTM
open Wiring (Tick Script Field get getCode send right left mark mark_read)
variable {i j n r m t k u : ℕ} {x y z o : List Bool}

open Batch (Query Mode encMode)
open Portable (Shape encShape)
open Wiring (script count pins)
open FinitePE BlockSampler

def readTick : List Bool → Tick
  | [a,b,c,d] => ⟨Wiring.direction a b,Wiring.output c d⟩
  | _ => right

def readOp (u : List Bool) : Op := ((unframe u).length,readTick (dropFrame u))

def scan : ℕ → List Bool → Code
  | 0,_ => []
  | _+1,[] => []
  | n+1,b::v => readOp (unframe (b::v)) :: scan n (dropFrame (b::v))

def load (x : List Bool) := machine (scan x.length x)

theorem readTick_ok (a : Tick) : readTick (Wiring.encTick a) = a := by
  rcases a with ⟨_|_|_,_|(_|(_|_))⟩ <;> rfl

theorem readOp_ok (a : Op) : readOp (encOp a) = a := by
  simp only [readOp,encOp,encPair_apply,unframe_frame_append,dropFrame_frame_append,
    readTick_ok,encUnary_apply,List.length_replicate]

theorem scan_ok (p : Code) (h : (encCode p).length ≤ n) : scan n (encCode p) = p := by
  induction p generalizing n with
  | nil => cases n <;> rfl
  | cons a p ih =>
    have u : encCode (a::p) = MultiTapeTM.frame (encOp a) ++ encCode p := rfl
    have w : 0 < (MultiTapeTM.frame (encOp a)).length := by simp
    rw [u,List.length_append] at h
    cases n with
    | zero => omega
    | succ n =>
      have v (x : List Bool) (e : 0 < x.length) :
          scan (n+1) x = readOp (unframe x) :: scan n (dropFrame x) := by
        cases x with
        | nil => simp at e
        | cons => rfl
      rw [u,v _ (by rw [List.length_append]; omega),unframe_frame_append,dropFrame_frame_append,
        readOp_ok,ih (by omega)]

def build (a : Source) := encCode (program a.1 a.2)

theorem load_ok (b : Board) (n : ℕ) : load (build (b,n)) = generator b n := by
  simp only [load,build,scan_ok _ le_rfl,generator]

structure Builder where
  device : Device
  c : ℕ
  e : ℕ
  run : ∀ a n, (encSource a).length ≤ n →
    (device.machine (c*(n+1)^e)).run (encSource a) = PMF.pure (build a)

theorem available : Nonempty Builder := by
  obtain ⟨k,S,fin,t,c,e,_,_,_,v⟩ := compile
  let i := Finite.equivFin S
  refine ⟨Device.pack i t.q₀ t.tr,c,e,?_⟩
  intro x n h
  rw [Device.pack_run,Device.normalize]
  exact v x n h

namespace Builder
variable (B : Builder)
def machine (n : ℕ) := B.device.machine (B.c*(n+1)^B.e)

theorem deterministic (n : ℕ) : (B.machine n).Deterministic := Device.deterministic _ _
theorem constant (n : ℕ) : (B.machine n).descLen = (B.machine 0).descLen := rfl
theorem clock (n : ℕ) : (B.machine n).time = B.c*(n+1)^B.e := rfl

theorem cost {N : ℕ → ℕ} {g : ℕ} (v : PolyCost N g) :
    PolyCost (fun i => (B.machine (N i)).cost) (g*B.e) := by
  have a := (v.add (PolyCost.const 1)).weaken (b := g) (by simp)
  have b := (PolyCost.const B.c).mul (a.pow B.e)
  exact (b.add (PolyCost.const (B.machine 0).descLen)).weaken (by simp)

theorem produces (b : Board) (n : ℕ) :
    let src := encSource (b,n)
    PMF.map load ((B.machine src.length).run src) = PMF.pure (generator b n) := by
  dsimp only
  rw [machine,B.run _ _ le_rfl,PMF.pure_map,load_ok]

end Builder

end ExpLUTSaved.Uniform.Switch
