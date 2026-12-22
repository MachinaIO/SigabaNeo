import PE.ExpLUT.Practical.Reliability.CalendarStore

/-! Explicit in-place conversion of the packed callback buffer. The slot model keeps the host's native endianness abstract. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Bus
set_option maxRecDepth 2400

abbrev Bytes := ℕ → UInt8

def packet (m : Bytes) (i : ℕ) : Packet := fun j => m (8*i+j.val)

def decode (p : Packet) := assemble (List.ofFn p)

/-- One aligned 8-byte region. Its representation switches from raw
callback bytes to a native 64-bit word after a single conversion. -/
inductive Cell where
  | raw (bytes : Packet)
  | ready (word : UInt64)

abbrev Heap := ℕ → Cell

def entered (m : Bytes) : Heap := fun i => .raw (packet m i)

def convert (c : Cell) : Cell :=
  match c with
  | .raw bs => .ready (decode bs)
  | .ready w => .ready w

def step (h : Heap) (i : ℕ) : Heap := Function.update h i (convert (h i))

def inPlace (m : Bytes) (n : ℕ) : Heap :=
  (List.range n).foldl step (entered m)

theorem aligned {i k : ℕ} (j b : Fin 8) :
    8*i+j.val = 8*k+b.val ↔ i = k ∧ j = b := by
  rw [Fin.ext_iff]; omega

theorem current (m : Bytes) (n i : ℕ) :
    inPlace m n i =
      if i < n then .ready (decode (packet m i)) else .raw (packet m i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [inPlace,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change step (inPlace m n) n i = _
    by_cases h : i = n
    · subst i
      rw [step,Function.update_self,ih,ite_eq_right (lt_irrefl n),ite_eq_left (Nat.lt_succ_self n)]
      rfl
    · rw [step,Function.update_of_ne h,ih]
      split_ifs <;> first | rfl | omega

theorem input_intact (m : Bytes) (n i : ℕ) (h : n ≤ i) :
    inPlace m n i = .raw (packet m i) := by
  rw [current,ite_eq_right (not_lt.mpr h)]

def ordinal (d : Read) (i : d.Index) := i.1.val*d.width+i.2.val

theorem ordinal_bound {d : Read} (i : d.Index) : ordinal d i < d.count*d.width := by
  have h := Nat.mul_le_mul_right d.width i.1.isLt
  change (i.1.val+1)*d.width ≤ _ at h
  rw [Nat.succ_mul] at h
  unfold ordinal
  omega

theorem distinct {d : Read} : Function.Injective (ordinal d) := by
  intro i j he
  have ho (x y : d.Index) (h : x.1 < y.1) : ordinal d x < ordinal d y := by
    have hu := Nat.mul_le_mul_right d.width (show x.1.val+1 ≤ y.1.val from h)
    rw [Nat.succ_mul] at hu
    unfold ordinal
    omega
  rcases lt_trichotomy i.1 j.1 with hl|heq|hl
  · exact ((ho i j hl).ne he).elim
  · apply Prod.ext heq
    rw [ordinal,ordinal,heq] at he
    exact Fin.ext (Nat.add_left_cancel he)
  · exact ((ho j i hl).ne he.symm).elim

theorem covering (d : Read) (i : Fin (d.count*d.width)) :
    ∃! x : d.Index, ordinal d x = i.val := by
  let e := finProdFinEquiv (m := d.count) (n := d.width)
  have ho (x : d.Index) : ordinal d x = (e x).val := by
    change x.1.val*d.width+x.2.val = x.2.val+d.width*x.1.val
    ring
  have hi : ordinal d (e.symm i) = i.val := by rw [ho,e.apply_symm_apply]
  exact ⟨e.symm i,hi,fun _ h => distinct (h.trans hi.symm)⟩

#print axioms current
#print axioms covering
end Bus

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
