import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Batch
import SigabaNeoStd.Circuit.Unsigned.Fields
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.VoteRanks

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Routing
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Compiled.Ballot
variable {C : Context} {r : C.Input} {g : ℕ → Bool} {v : ℕ → ℕ}
  {f : ℕ → Flag C} {a : ℕ → U64 C} {n i : ℕ}

/-- The running population count gives both the rank of a vote and the
number of extra random triples consumed. -/
def prefixCount (f : ℕ → Flag C) : ℕ → NatWire C
  | 0 => lit 0
  | i+1 => (prefixCount f i).add (bit (f i))

theorem prefixCount_eq (hf : ∀ j < n, (f j).test r = g j) (hi : i ≤ n) :
    (prefixCount f i).read r = rank g i := by
  induction i with
  | zero => rw [prefixCount,read_lit,rank_zero]
  | succ i ih =>
    rw [prefixCount,read_add,ih (by omega),read_bit,hf i hi,rank_succ]
    cases g i <;> rfl

/-- The rank and validity of each lane are computed once before routing. -/
def label (f : ℕ → Flag C) (i : ℕ) : Word C 7 :=
  ((bit (f i)).low 1).cat ((prefixCount f i).low 6)

def tags (g : ℕ → Bool) (i : ℕ) :=
  BitVec.ofNat 1 (g i).toNat ++ BitVec.ofNat 6 (rank g i)

theorem label_eq (hf : ∀ j < 32, (f j).test r = g j) (hi : i < 32) :
    (label f i).bits r = tags g i := by
  rw [label,Word.bits_cat,bits_low,bits_low,read_bit,hf _ hi,prefixCount_eq hf hi.le]
  rfl

def matchesAt (z : Word C 7) (m : NatWire C) :=
  (Word.upper 1 6 z).asFlag.and ((ofWord (Word.lower 1 6 z)).eq m)

theorem matchesAt_eq {z : Word C 7} (hz : z.bits r = tags g i) (hi : i < 32) (m : NatWire C) :
    (matchesAt z m).test r = (g i && rank g i == m.read r) := by
  have h : rank g i < 2^6 := (rank_le ..).trans_lt (by omega)
  obtain ⟨u,l⟩ := Word.split_bits (m:=1) (n:=6) hz
  rw [matchesAt,Flag.test_and,Word.asFlag_eq u,test_eq,Word.scalar l h]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]

def select (labels : ℕ → Word C 7) (a : ℕ → U64 C) (m : NatWire C) :
    List ℕ → U64 C
  | [] => a 0
  | j::js => Word.choose (matchesAt (labels j) m) (a j) (select labels a m js)

theorem select_eq {labels : ℕ → Word C 7}
    (hl : ∀ j < 32, (labels j).bits r = tags g j)
    (ha : ∀ j < 32, ((a j).bits r).toNat = v j) (m : NatWire C)
    (js : List ℕ) (hj : ∀ j ∈ js, j < 32) :
    ((select labels a m js).bits r).toNat =
      v ((js.find? fun j ↦ g j && rank g j == m.read r).getD 0) := by
  induction js with
  | nil => exact ha 0 (by decide)
  | cons j js ih =>
    have lt := hj j List.mem_cons_self
    rw [select,Word.bits_choose,matchesAt_eq (hl j lt) lt,List.find?_cons]
    cases g j && rank g j == m.read r
    · exact ih (fun k h ↦ hj k (List.mem_cons_of_mem _ h))
    · exact ha j lt

def route (labels : ℕ → Word C 7) (a : ℕ → U64 C) (made : NatWire C) (j : ℕ) :=
  select labels a ((lit j).sub made) (List.range 32)

theorem route_eq {labels : ℕ → Word C 7}
    (hl : ∀ j < 32, (labels j).bits r = tags g j)
    (ha : ∀ j < 32, ((a j).bits r).toNat = v j) (made : NatWire C) (j : ℕ) :
    ((route labels a made j).bits r).toNat = v (pick g (j-made.read r)) := by
  rw [route,select_eq hl ha _ _ (fun _ h ↦ List.mem_range.mp h),read_sub,read_lit,pick]

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Routing
