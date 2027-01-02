import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.DrawTrial

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.StreamDraw
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

/-! The only input-dependent control is the cursor. Candidate and suffix
reads are statically wired. Each step shares both the comparison result
and the next cursor before the next tape position. -/

open Compiled Compiled.Gadget
variable {C : Context} {r : C.Input} {p : Plan} {a : Draw p} {j start n : ℕ}

def answer : Option Digit → BitVec (1+(64+38))
  | none => 0
  | some y => record true y.value y.pos

def success (x : Reply C) := (Word.upper 1 (64+38) x).asFlag
def fields (x : Reply C) := Word.lower 1 (64+38) x
def digit (x : Reply C) := Word.upper 64 38 (fields x)
def cursor (x : Reply C) := Word.lower 64 38 (fields x)

theorem projections {x : Reply C} {b : Bool} {y z : ℕ}
    (hx : x.bits r = record b y z) (hy : y < 2^64) (hz : z < 2^38) :
    (success x).test r = b ∧ ((digit x).bits r).toNat = y ∧ ((cursor x).bits r).toNat = z := by
  obtain ⟨f,g⟩ := Word.split_bits (m:=1) (n:=64+38) hx
  obtain ⟨v,w⟩ := Word.split_bits (m:=64) (n:=38) g
  exact ⟨Word.asFlag_eq f,Word.scalar v hy,Word.scalar w hz⟩

def scan (p : Plan) (i : ℕ) :
    ℕ → {C : Context} → ℕ → Source p C → Word C 38 → Reply C
  | 0,_,_,_,_ => .constant _ 0
  | n+1,_,j,x,start =>
    if j+(config p i).step ≤ p.limit then
      x.shareThree start (step p i x j) fun z k t ↦
        let active := (ofWord k).eq (lit j)
        let next := Word.choose active (cursor t) k
        Word.choose (active.and (success t)) t (scan p i n (j+1) z next)
    else .constant _ 0

theorem scan_eq {x : Source p C} {k : Word C 38} (h : a.Valid)
    (hx : x.bits r = argument a) (hk : (k.bits r).toNat = start)
    (hj : j ≤ start) (hn : p.limit ≤ j+n) :
    (scan p a.state.i n j x k).bits r = answer (serial a start) := by
  have hp := pace a
  induction n generalizing C j start with
  | zero =>
    rw [scan,end_eq _ _ (by unfold after;omega),Word.bits_constant];rfl
  | succ n ih =>
    rw [scan,show j+(config p a.state.i).step = after a j from rfl]
    split
    · rename_i available
      apply Word.shareThree_eq
      intro D s y b t hy hb ht
      rw [hx] at hy
      rw [step_eq h hx available] at ht
      have lt : nextPos a j < 2^38 := by
        have := h.state.plan.budget
        unfold nextPos
        split <;> omega
      obtain ⟨flag,_,more⟩ := projections ht (a.value_lt j 0) lt
      rw [Word.bits_choose,Flag.test_and,flag,NatWire.test_eq,read_ofWord,hb,hk,read_lit]
      by_cases eq : start = j
      · rw [eq] at hk ⊢
        rw [decide_eq_true (Eq.refl j),Bool.true_and]
        have recStep := ih (j:=j+1) (start:=nextPos a j) hy
          (k:=Word.choose ((ofWord b).eq (lit j)) (cursor t) b)
          (by rw [Word.bits_choose,NatWire.test_eq,read_ofWord,hb,hk,read_lit,
              ite_eq_left (by simp),more]) (advance a j) (by omega)
        rw [serial,dite_eq_left available,recStep]
        by_cases room : nextPos a j ≤ p.limit
        · rw [ite_eq_left room]
          split
          · rename_i kept
            rw [ht,packStep,ite_eq_left room,kept]; rfl
          · rfl
        · rw [ite_eq_right room,ite_eq_right (by decide),
            end_eq _ _ (by unfold after;omega),ite_eq_right room]
      · rw [decide_eq_false eq,Bool.false_and,ite_eq_right (by decide)]
        apply ih hy _ (by omega) (by omega)
        rw [Word.bits_choose,NatWire.test_eq,read_ofWord,hb,hk,read_lit,
          ite_eq_right (by simp [eq]),hk]
    · rename_i stop
      rw [end_eq _ _ (by unfold after at *;omega),Word.bits_constant];rfl

theorem draw_eq {x : Source p C} {k : Word C 38} (h : a.Valid)
    (hx : x.bits r = argument a) (hk : (k.bits r).toNat = start) :
    (scan p a.state.i p.limit 0 x k).bits r = answer (a.sample start) := by
  rw [sample_eq]
  exact scan_eq h hx hk (Nat.zero_le _) (by omega)

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.StreamDraw
