import SigabaNeoStd.Circuit.Bridge.Circuit
import SigabaNeoStd.Circuit.Bridge.Ports

/-! A circuit compiles once, independently of the input and random bits. The resulting
program reads the encoded wires in order and has exactly Circuit.work instructions of type NAND. -/
namespace SigabaNeo.Fixed.Compilation
open SigabaNeo.Circuit.Direct
set_option autoImplicit false
set_option maxHeartbeats 600000

open Simulation

variable {Γ Δ : List Ty} {s : Nat} {x : Bus}

def inputLinks : (Γ : List Ty) → Nat → Links Γ
    | [],_ => .nil
    | t::ts,i => .cons (pins i) (inputLinks ts (i+t.width))

theorem wired_inputs (ρ : Env Γ) (i : Nat) (bound : i+total Γ ≤ s)
    (h : ∀ j < total Γ, x (i+j) = stream (encode ρ) j) : Wired s x (inputLinks Γ i) ρ := by
  induction ρ generalizing i with
  | nil => exact Wired.nil _ _
  | @cons t ts v vs ih =>
    have hl : (word v.data).length=t.width := by simp [word]
    rw [total_cons] at bound
    simp only [total_cons,encode,stream_append,hl] at h
    apply Wired.cons
    · intro j hj
      refine ⟨show i+j < s by omega,?_⟩
      change x (i+j) = _
      rw [h j (by omega),append_left hj,stream_word v.data j hj]
    · apply ih _ (by omega)
      intro j hj
      rw [Nat.add_assoc,h _ (by omega),append_right]

def outputs : {Γ : List Ty} → Links Γ → List Pin
  | [],.nil => []
  | t::_,.cons p ps => (List.ofFn fun i : Fin t.width => p i) ++ outputs ps

theorem outputs_correct {p : Links Γ} {ρ : Env Γ} (h : Wired s x p ρ) :
    (∀ a ∈ outputs p, Ready s a) ∧ (outputs p).map (Pin.read x) = encode ρ := by
  induction p with
  | nil => cases ρ; exact ⟨by simp [outputs],rfl⟩
  | @cons t ts q qs ih =>
    cases ρ with
    | cons v vs =>
      obtain ⟨ho,he⟩ := ih (ρ:=vs) (fun j => h (.prev j))
      rw [outputs,encode,List.map_append,he]
      constructor
      · intro a ha
        rcases List.mem_append.mp ha with ha|ha
        · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
          exact (h .here i i.isLt).1
        · exact ho a ha
      · rw [List.map_ofFn,word]
        congr 2
        funext i
        rw [← BitVec.getLsbD_eq_getElem]
        exact (h .here i i.isLt).2

structure Program where
  input : Nat
  gates : Code
  ports : List Pin

def compile (g : Circuit Γ Δ) : Program :=
  let n := total Γ + g.coins
  let z := circuit g (inputLinks Γ 0) (pins (total Γ)) n
  ⟨n,z.1,outputs z.2⟩

def Program.eval (p : Program) (bs : List Bool) : List Bool :=
  p.ports.map (Pin.read (execute p.input (stream bs) p.gates))

structure Valid (p : Program) (g : Circuit Γ Δ) : Prop where
  inputs : p.input = total Γ + g.coins
  gates : p.gates.length = g.work
  ordered : Ordered p.input p.gates
  ready : ∀ a ∈ p.ports, Ready (p.input+p.gates.length) a
  ports : p.ports.length = total Δ

theorem compile_correct (g : Circuit Γ Δ) (ρ : Env Γ) (r : BitVec g.coins) :
    Valid (compile g) g ∧ (compile g).eval (encode ρ ++ word r) = encode (g.run ρ r) := by
  let s := total Γ + g.coins
  let x := stream (encode ρ ++ word r)
  have hl : (encode ρ).length = total Γ := encode_size ρ
  have hp : Wired s x (inputLinks Γ 0) ρ := by
    apply wired_inputs ρ 0 (by dsimp [s];omega)
    intro i hi
    rw [Nat.zero_add]
    dsimp [x]
    rw [stream_append,hl,append_left hi]
  have hr : Word s x (pins (total Γ)) r := by
    intro i hi
    refine ⟨show total Γ+i < s from Nat.add_lt_add_left hi _,?_⟩
    change stream (encode ρ ++ word r) (total Γ+i) = _
    rw [stream_append,hl,append_right,stream_word r _ hi]
  obtain ⟨hlen,hord,he⟩ := circuit_correct g hp hr
  obtain ⟨hready,hout⟩ := outputs_correct he
  refine ⟨⟨rfl,hlen,hord,?_,?_⟩,hout⟩
  · dsimp [compile]
    rw [hlen]
    exact hready
  · have ho := congrArg List.length hout
    rw [List.length_map,encode_size] at ho
    exact ho

def zeros : (Γ : List Ty) → Env Γ
  | [] => .nil
  | _::ts => .cons ⟨0⟩ (zeros ts)

theorem compile_valid (g : Circuit Γ Δ) : Valid (compile g) g :=
  (compile_correct g (zeros Γ) 0).1

end SigabaNeo.Fixed.Compilation
