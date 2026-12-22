import PE.ExpLUT.Practical.CircuitUniformSwitchSize

/-! The real clock includes every skipped branch and all input head motion.
The zero-work-tape convention is the one used by Machine.descLen. -/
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

theorem choose_bound {F : ℕ → Code} (v : ∀ i ≤ n, (F i).length ≤ m) :
    (choose n F).length ≤ (n+1)*(m+1)+1 := by
  have h (l : List ℕ) (e : ∀ i ∈ l, i ≤ n) :
      (l.flatMap (fun i => branch (F i).length :: F i)).length ≤ l.length*(m+1) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have a := ih (fun j hj => e j (List.mem_cons_of_mem _ hj))
      have b := v i (e i (by simp))
      rw [List.flatMap_cons,List.length_append,List.length_cons,List.length_cons,Nat.succ_mul]
      omega
  rw [choose,List.length_append,List.length_singleton]
  have a := h (List.range (n+1)) (fun _ hi => Nat.le_of_lt_succ (List.mem_range.mp hi))
  rw [List.length_range] at a
  exact Nat.add_le_add_right a 1

theorem pair_bound {F : Mode → Code} (v : ∀ a, (F a).length ≤ m) :
    (pairRead F).length ≤ 4*m+3 := by
  have a := v (false,false)
  have b := v (false,true)
  have c := v (true,false)
  have d := v (true,true)
  simp only [pairRead,fork,List.length_cons,List.length_append]
  omega

def capacityBits (b : Board) := b.2+70*64
def units (b : Board) (n : ℕ) :=
  (n+n+1)*((encShape b.1).length+capacityBits b+n+1)
def words (b : Board) (n : ℕ) := 24000*(units b n)^2
def steps (b : Board) (n : ℕ) := words b n * (2*capacityBits b+1)
def bill (b : Board) (n : ℕ) :=
  16*((n+1)*((n+1)*(steps b n+2)+2)+1)+15

theorem width_le (b : Board) (a : Mode) : width b a ≤ capacityBits b := by
  unfold width capacityBits
  split_ifs <;> omega

theorem volume (b : Board) (q : Query) (ht : t ≤ n) (hr : q.2.2 ≤ n) :
    Meter.units b.1 q t (width b q.1) ≤ units b n := by
  have w := width_le b q.1
  unfold Meter.units units
  exact Nat.mul_le_mul (by omega) (by omega)

theorem words_le (b : Board) (q : Query) (ht : t ≤ n) (hr : q.2.2 ≤ n) (e : x.length = width b q.1) :
    (Wiring.generate b.1 q t x).length ≤ words b n := by
  have u := Meter.serialized b.1 q t x
  rw [e] at u
  exact u.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (volume b q ht hr) _))

theorem leaf_bound (b : Board) (q : Query) (ht : t ≤ n) (hr : q.2.2 ≤ n) :
    (leaf (script (b.1,q,t,width b q.1))).length ≤ steps b n+1 := by
  let w := Wiring.compiler b.1 q t (width b q.1)
  let x := List.replicate (width b q.1) false
  have e : x.length = width b q.1 := List.length_replicate
  have a := (w.time e).trans (Nat.mul_le_mul (words_le b q ht hr e) (by
    have := width_le b q.1
    exact show 2*width b q.1+1 ≤ 2*capacityBits b+1 by omega))
  rw [leaf,List.length_append,List.length_map,List.length_singleton]
  exact Nat.add_le_add_right a 1

theorem program_bound (b : Board) (n : ℕ) : (program b n).length ≤ bill b n := by
  let m := (n+1)*((n+1)*(steps b n+2)+2)+1
  have v : 4*(4*m+3)+3 = bill b n := by unfold m bill; ring
  rw [←v]
  exact pair_bound fun a => pair_bound fun j => choose_bound fun t ht =>
    choose_bound fun r hr => leaf_bound b (a,j,r) ht hr

theorem states (b : Board) (n : ℕ) : (generator b n).states = (generator b n).time+1 := rfl
theorem clock (b : Board) (n : ℕ) : (generator b n).time ≤ bill b n := program_bound b n
theorem cost (b : Board) (n : ℕ) :
    let q := (generator b n).time+1
    (generator b n).cost = (generator b n).time+6*q*(4+q.size) := by
  dsimp only
  rw [Machine.cost,Machine.descLen,states]
  change _ + 6 * _ * 3^0 * 3^0 * Machine.entryBits 0 _ 0 = _
  simp [Machine.entryBits]

end ExpLUTSaved.Uniform.Switch
