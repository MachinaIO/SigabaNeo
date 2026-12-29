import SigabaNeoStd.Circuit.Bridge.Logic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Feature

/-! Read the symbols under the heads from shared position and cell wires. -/
namespace SigabaNeo.Fixed.Simulation
open SigabaNeo.Circuit.Direct Block
set_option autoImplicit false
set_option maxHeartbeats 600000
open Turing MultiTapeTM Feature
noncomputable section
variable {k n m T : Nat} {Q : Type} {bs : List Bool} {c : Cfg k Bool Q bs} {x : Bus}


variable [Fintype Q] [DecidableEq Q]

def regs (k n T : Nat) (Q : Type) [Fintype Q] := (basic n T : List (Feature k Q)).length

def atReg (n T : Nat) (φ : Feature k Q) := wire ((basic n T).idxOf φ)

structure Encodes (n T m : Nat) (x : Bus) {bs : List Bool} (cfg : Cfg k Bool Q bs) : Prop where
  basicAt : ∀ φ ∈ basic n T, (x ((basic n T).idxOf φ) ↔ φ.Holds cfg)
  emitted : ∀ i < m, x (regs k n T Q+i) = stream cfg.output.reverse i

structure WithInput (n T m : Nat) (x : Bus) {bs : List Bool} (cfg : Cfg k Bool Q bs) : Prop
    extends Encodes n T m x cfg where
  length : bs.length = n
  input : ∀ i < n, x (regs k n T Q+m+i) = stream bs i
  bounds : ∀ i, |cfg.workTapePos i| ≤ (T : ℤ)

theorem Encodes.atReg (h : Encodes n T m x c) {φ : Feature k Q} (hφ : φ ∈ basic n T) :
    (Simulation.atReg n T φ).run x 0 ↔ φ.Holds c := by
  rw [Simulation.atReg,wire_at,Nat.add_zero]
  exact h.basicAt φ hφ

def matchInput (offset n j : Nat) (s : Option Bool) : Block :=
  if j=0 ∨ n<j then lit s.isNone else
    match s with
    | none => lit false
    | some b => polarity b (wire (offset+(j-1)))

theorem matchInput_iff {p : Nat} (hl : bs.length = n) (hi : ∀ i < n, x (p+i) = stream bs i)
    (j : Nat) (s : Option Bool) :
    (matchInput p n j s).run x 0 ↔ inputAt bs j = s := by
  by_cases he : j=0
  · cases s <;> simp [matchInput,he,inputAt]
  by_cases hj : n<j
  · have h : bs.length ≤ j-1 := by omega
    cases s <;> simp [matchInput,hj,inputAt,he,List.getElem?_eq_none h]
  have h : j-1 < bs.length := by omega
  rw [matchInput.eq_def,ite_eq_right (by omega),inputAt,ite_eq_right he,List.getElem?_eq_getElem h]
  cases s with
  | none => simp
  | some b =>
    simp only [polarity_iff,wire_at,Nat.add_zero,hi _ (by omega : j-1<n)]
    simp [stream,List.getD,h]

def inputIs (k n T m : Nat) (Q : Type) [Fintype Q] [DecidableEq Q] (s : Option Bool) :=
  someOf (List.range (n+2)) fun j => band (atReg n T (.inPos j : Feature k Q))
    (matchInput (regs k n T Q+m) n j s)

def workIs (n T : Nat) (Q : Type) [Fintype Q] [DecidableEq Q] (i : Fin k) (s : Option Bool) :=
  someOf (windowList T) fun z => band (atReg n T (.head i z : Feature k Q))
    (atReg n T (.cell i z s : Feature k Q))

def situation (n T m : Nat) (y : Situation k Q) :=
  band (atReg n T (.state (some y.1) : Feature k Q))
    (band (inputIs k n T m Q y.2.1)
      (each (List.finRange k) (fun i => workIs n T Q i (y.2.2 i))))

theorem inputIs_iff (h : WithInput n T m x c) (s : Option Bool) :
    (inputIs k n T m Q s).run x 0 ↔ (inRead s).Holds c := by
  rw [inputIs,someOf_iff,holds_inRead_iff,h.length]
  simp only [List.mem_range,Finset.mem_range,band_bit,Bool.and_eq_true]
  exact exists_congr fun j => and_congr_right fun hj =>
    and_congr (h.atReg (inPos_mem_basic hj)) (matchInput_iff h.length h.input j s)

theorem workIs_iff (h : WithInput n T m x c) (i : Fin k) (s : Option Bool) :
    (workIs n T Q i s).run x 0 ↔ (read i s).Holds c := by
  rw [workIs,someOf_iff,holds_read_iff (h.bounds i)]
  simp only [mem_windowList,mem_window_iff_abs_le,band_bit,Bool.and_eq_true]
  exact exists_congr fun z => and_congr_right fun hz =>
    and_congr (h.atReg (head_mem_basic i hz)) (h.atReg (cell_mem_basic i hz s))

theorem situation_iff (h : WithInput n T m x c) (y : Situation k Q) :
    (situation n T m y).run x 0 ↔ (sit y).Holds c := by
  simp only [situation,band_bit,Bool.and_eq_true,each_iff,List.mem_finRange,forall_true_left,
    h.atReg (state_mem_basic _),inputIs_iff h,workIs_iff h,holds_sit_iff]

end

end SigabaNeo.Fixed.Simulation
