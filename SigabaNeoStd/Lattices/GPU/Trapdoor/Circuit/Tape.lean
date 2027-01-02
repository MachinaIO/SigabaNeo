import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Memory

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {C : Context}

abbrev Tape (C : Context) := ℕ → U64 C

namespace Tape

def read (a : Tape C) (r : C.Input) : WordTape :=
  fun i ↦ (a i).bits r |>.toFin

def bank (x : Ram C) : Tape C := fun i ↦ x.raw 4 (0+8*i) 8

theorem read_bank (x : Ram C) (r : C.Input) : read (bank x) r = (Ram.read x r).tape 0 := by
  funext i
  apply Fin.ext
  exact Ram.raw_eq ..

def atIndex (a : Tape C) (i : ℕ) := ofWord (a i)

@[simp] theorem atIndex_eq (a : Tape C) (i : ℕ) (r : C.Input) :
    (atIndex a i).read r = (read a r i).val := rfl

end Tape

namespace Draw
open SigabaNeo.Lattices.GPU.Trapdoor.Uniform
local notation "B" => (2^64 : ℕ)

/-- A one-bit failure marker is above the 64-bit candidate. Only the first
accepted candidate is reduced. -/
def pick (x : Tape C) (p : ℕ) : ℕ → ℕ → NatWire C
  | _, 0 => lit B
  | i, n+1 =>
    let a := x.atIndex i
    mux (a.lt (lit (cutoff p))) a (pick x p (i+1) n)

def finish (p a : ℕ) := if a = B then none else some (a%p)

theorem pick_eq (x : Tape C) (p i n : ℕ) (r : C.Input) :
    finish p ((pick x p i n).read r) = sample (x.read r) p i n := by
  induction n generalizing i with
  | zero => rw [pick,read_lit,sample_zero,finish,ite_eq_left rfl]
  | succ n ih =>
    rw [pick,read_mux,test_lt,Tape.atIndex_eq,read_lit]
    by_cases hp : p = 0
    · subst p
      simp only [cutoff,Nat.div_zero,Nat.mul_zero,Nat.not_lt_zero,decide_false,
        Bool.false_eq_true,ite_false,ih,sample,dite_true]
    rw [sample_succ (Nat.pos_of_ne_zero hp)]
    by_cases h : (x.read r i).val < cutoff p
    · rw [ite_eq_left h,ite_eq_left (decide_eq_true h),finish,
        ite_eq_right (x.read r i).isLt.ne]
    · rw [ite_eq_right h,ite_eq_right (by simpa using h),ih]

def code (a : Option ℕ) := a.getD B

def draw (x : Tape C) (p i n : ℕ) : Word C 65 :=
  (pick x p i n).wire.share (.constant 0 0) fun a _ ↦
    let z := ofWord a
    (mux (z.eq (lit B)) (lit B) (z.rem p)).low 65

theorem draw_eq (x : Tape C) (p i n : ℕ) (r : C.Input) :
    (draw x p i n).bits r = BitVec.ofNat 65 (code (sample (x.read r) p i n)) := by
  apply Word.share_eq
  intro D s a _ ha _
  have eq : (ofWord a).read s = (pick x p i n).read r := by rw [read_ofWord,ha]; rfl
  rw [bits_low,← pick_eq x p i n r]
  simp only [read_mux,NatWire.test_eq,eq,read_lit,read_rem,decide_eq_true_eq,code,finish]
  split <;> rfl

theorem room (x : WordTape) (p i n : ℕ) {v : ℕ} (h : sample x p i n = some v) : v < B := by
  by_cases hp : p = 0
  · simp [sample,hp] at h
  induction n generalizing i with
  | zero => rw [sample_zero] at h; contradiction
  | succ n ih =>
    rw [sample_succ (Nat.pos_of_ne_zero hp)] at h
    split at h
    · rw [← Option.some.inj h]; exact (Nat.mod_le ..).trans_lt (x i).isLt
    · exact ih _ h

def failed (z : Word C 65) := z.eq (.constant 65 B)
def value (z : Word C 65) (d : ℕ) := mux (failed z) (lit d) (ofWord (z.slice 0 64))

theorem failed_eq {z : Word C 65} {r : C.Input} {x : WordTape} {p i n : ℕ}
    (h : z.bits r = BitVec.ofNat 65 (code (sample x p i n))) :
    (failed z).test r = (sample x p i n).isNone := by
  rw [failed,Word.test_eq,h,Word.bits_constant]
  cases e : sample x p i n with
  | none => rfl
  | some v =>
    have hv := room x p i n e
    refine decide_eq_false ?_
    rw [← BitVec.toNat_inj,code,Option.getD_some,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega

theorem value_eq {z : Word C 65} {r : C.Input} {x : WordTape} {p i n : ℕ}
    (h : z.bits r = BitVec.ofNat 65 (code (sample x p i n))) (d : ℕ) :
    (value z d).read r = (sample x p i n).getD d := by
  rw [value,read_mux,failed_eq h,read_lit,read_ofWord,Word.bits_slice,h]
  cases e : sample x p i n with
  | none => rfl
  | some v =>
    have hv := room x p i n e
    simp only [code,Option.getD_some,BitVec.extractLsb'_toNat,Nat.shiftRight_zero,
      BitVec.toNat_ofNat,Option.isNone_some,Bool.false_eq_true,ite_false]
    omega

end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.NAND
