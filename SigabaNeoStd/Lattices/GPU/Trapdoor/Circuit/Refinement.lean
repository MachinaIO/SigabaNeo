import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Online
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Proposal
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Host

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.SamplePlan
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

/-! Only status 5 consumes another refinement. The saved proposal and its
uniform variate pass through the same resident bank. A single 64-bit
counter tracks the number of executed refills across proposals. -/
variable {C : Context} {r : C.Input} {s : Shape} {n w count : ℕ}

abbrev Round (s : Shape) (C : Context) := Word C (64+width s)
def counter (s : Shape) (x : Round s C) := Word.upper 64 (width s) x
def bank (s : Shape) (x : Round s C) := Word.lower 64 (width s) x
def status (s : Shape) (x : Image s C) := (memory s x).word 3 s.drawStatus 4

theorem status_eq (s : Shape) (x : Image s C) (r : C.Input) :
    (status s x).read r = Sampler.status s (read s (x.bits r)) := by
  rw [status,Ram.read_word,memory,Store.read_wires];rfl

def inc (x : U64 C) := ((ofWord x).add (lit 1)).low 64

private theorem inc_eq {x : U64 C} (hx : x.bits r = BitVec.ofNat 64 count) :
    (inc x).bits r = BitVec.ofNat 64 (count+1) := by
  rw [inc,bits_low,read_add,read_lit,read_ofWord,hx,BitVec.toNat_ofNat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_add_mod]

def review (h : s.Valid) : ℕ → {C : Context} → Round s C → Round s C
  | 0,_,x => x
  | n+1,_,x =>
    x.share (.constant 0 0) fun b _ ↦
      let y := bank s b
      let next := Pass.run (refineOnce (device s) h (s.sampling.refinements-(n+1)+1)) y
      Word.choose ((status s y).eq (lit 5))
        (review h n ((inc (counter s b)).cat next)) b

/-- The continuation can observe the exact bank and the unbounded logical
count. The interface encodes its low 64 bits. -/
def Refined (s : Shape) (n : ℕ) (room : n ≤ s.sampling.refinements) (count : ℕ)
    (B : Bank) (x : BitVec (64+width s)) :=
  ∃ (c : ℕ) (b : BitVec (width s)), x = BitVec.ofNat 64 c ++ b ∧
    ∀ k : ℕ → Bank → Sampler s, (Sampler.refine s k n room count B).value (device s) =
      (k c (read s b)).value (device s)

theorem review_eq {x : Round s C} {b : BitVec (width s)}
    (h : s.Valid) (room : n ≤ s.sampling.refinements)
    (hx : x.bits r = BitVec.ofNat 64 count ++ b) :
    Refined s n room count (read s b) ((review h n x).bits r) := by
  induction n generalizing C count b with
  | zero => exact ⟨_,_,hx,fun _ ↦ rfl⟩
  | succ n ih =>
    rw [review]
    apply shared _ _ _ _ (Refined s (n+1) room count (read s b))
    intro D d y _ hy _
    rw [hx] at hy
    obtain ⟨l,m⟩ := Word.split_bits (m:=64) (n:=width s) hy
    have hb : (bank s y).bits d = b := m
    rw [Word.bits_choose,NatWire.test_eq,status_eq,hb,read_lit]
    by_cases req : Sampler.status s (read s b) = 5
    · rw [ite_eq_left (decide_eq_true req)]
      let next := Pass.run (refineOnce (device s) h (s.sampling.refinements-(n+1)+1)) (bank s y)
      have eq : (((inc (counter s y)).cat next).bits d) =
          BitVec.ofNat 64 (count+1) ++ next.bits d := by
        rw [Word.bits_cat,inc_eq (x:=counter s y) l]
      obtain ⟨c,z,hz,step⟩ := ih (by omega) eq
      refine ⟨c,z,hz,fun k ↦ ?_⟩
      rw [Sampler.refine,ite_eq_left req,Sampler.value]
      have hk := step k
      unfold next read at hk
      rw [Pass.run_eq,hb] at hk
      exact hk
    · rw [ite_eq_right (by simp [req])]
      refine ⟨count,b,hy,fun k ↦ ?_⟩
      rw [Sampler.refine,ite_eq_right req]

def attempt (h : s.Valid) (used : ℕ) (t : Word C w) (x : Ram C) (c : U64 C) :=
  let input := (x.fill 3 s.drawStatus 16 0).load t (used*s.perturbWords) s.perturbWords
  let y := propose (device s) h input
  review h s.sampling.refinements (c.cat (burn s y))

theorem attempt_eq (h : s.Valid) (used : ℕ) (t : Word C w) (x : Ram C) {c : U64 C}
    (hc : c.bits r = BitVec.ofNat 64 count) :
    Refined s s.sampling.refinements le_rfl count
      ((Sample.propose s (device s) (drawStart s (x.read r) (Driver.bytes (t.bits r)) used)).burn
        s.perturbWords) ((attempt h used t x c).bits r) := by
  let input := (x.fill 3 s.drawStatus 16 0).load t (used*s.perturbWords) s.perturbWords
  let y := propose (device s) h input
  have eq := review_eq h (n:=s.sampling.refinements) le_rfl (x:=c.cat (burn s y))
    (b:=(burn s y).bits r) (count:=count) (r:=r) (by rw [Word.bits_cat,hc])
  rw [burn_eq] at eq
  unfold y read input at eq
  rw [propose_eq,Ram.read_load,Ram.read_fill] at eq
  exact eq

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.SamplePlan
