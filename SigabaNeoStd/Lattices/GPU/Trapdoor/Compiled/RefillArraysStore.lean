import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillArraysFrame

/-!
# Six consecutive stores of one comparison array of decision_refill_kernel

Each of the three six-word arrays of the leader's local frame is written by six
consecutive stores through one base register, from six consecutive value registers. The
stores change no register and write exactly the bytes of the array.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Arrays
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Bounds (Stack.field)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {σ : Shape} {radix width : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc}
variable {a pc ptr reg : ℕ} {v : ℕ → ℕ} {M N : Mem} {R : WriteSet} {s : Thread}

/-- Six stores from instruction `pc`, through the base register `ptr` and from the value
registers `reg` to `reg+5`. -/
def Listing (σ : Shape) (radix width pc ptr reg : ℕ) : Prop :=
  ∀ i < 6, (σ.kernel radix width).body[pc+i]? =
    some (none,.st .weak (.sp .local) 4 (.disp ptr 64 (Int.ofNat (4*i))) [.reg (reg+i)])

/-- The state after the stores: only the program counter has moved. -/
structure Stored (s z : Thread) (pc : ℕ) : Prop where
  safe : z.fault = false
  line : z.pc = pc
  regs : z.regs = s.regs

theorem offset {x n : ℕ} (h : x+n < 2^64) :
    Lachesis.ofInt 64 ((x : ℤ) + Int.ofNat n) = x+n := by
  unfold Lachesis.ofInt
  simp only [Int.ofNat_eq_natCast]
  omega

/-- The six stores of an array from word `a` of the frame. The final memory holds the low
halves of the six value registers in that array, and is arbitrary elsewhere. -/
theorem stores (σ : Shape) (radix width : ℕ) (key draw work : Buffer) (k : ℕ)
    (heap : List Alloc) (code : Listing σ radix width pc ptr reg) (ha : a+6 ≤ 34)
        (hR : ∀ l, region a l → ¬R l)
    (safe : s.fault = false) (line : s.pc = pc) (first : s.regs ptr = some (base+4*a))
    (vals : ∀ i < 6, s.regs (reg+i) = some (v i))
    (hN : ∀ i < 6, Word (a+i) (v i % 2^32) N) :
    ∃ z, Lane (σ.machine radix width key draw work k heap) headLane R M N s z (region a) ∧
      Stored s z (pc+6) := by
  let P := σ.machine radix width key draw work k heap
  have hc : (P.env headLane).code = (σ.kernel radix width).body := rfl
  have run : ∀ n ≤ 6, ∃ z, Lane P headLane R M N s z (fun l => ∃ i < n, Stack.field (a+i) l) ∧
      Stored s z (pc+n) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨s,?_,safe,line,rfl⟩
      convert Lane.nil (P := P) (t := headLane) (R := R) (M := M) (N := N) s using 1
      funext l
      exact propext ⟨fun ⟨_,h,_⟩ => (Nat.not_lt_zero _ h).elim,fun h => h.elim⟩
    | succ n ih =>
      intro hn
      obtain ⟨z,path,sz,pz,rz⟩ := ih (by omega)
      have insn : (P.env headLane).code[z.pc]? = some (none,.st .weak (.sp .local) 4
          (.disp ptr 64 (Int.ofNat (4*n))) [.reg (reg+n)]) := by
        rw [hc,pz]
        exact code n (by omega)
      have addr : z.val (P.env headLane) (.disp ptr 64 (Int.ofNat (4*n))) =
          some (base+4*(a+n)) := by
        rw [TState.val,rz,first]
        have near : base+4*a+4*n < 2^64 := by
          unfold base
          omega
        exact congrArg some ((offset near).trans (by rw [Nat.mul_add,Nat.add_assoc]))
      have value : z.val (P.env headLane) (.reg (reg+n)) = some (v n) := by
        rw [TState.val,rz]
        exact vals n hn
      have step := Lane.store (R := R) (M := M) (N := N) sz insn addr value
        (put σ radix width key draw work k heap (by omega) (hN n (by omega)))
      refine ⟨z.adv,?_,sz,congrArg (·+1) pz,rz⟩
      convert path.append step (fun l ⟨i,hi,e⟩ => hR l ⟨i,by omega,e⟩) using 1
      funext l
      apply propext
      constructor
      · rintro ⟨i,hi,e⟩
        by_cases h : i < n
        · exact .inl ⟨i,h,e⟩
        · exact .inr ((show i = n by omega) ▸ e)
      · rintro (⟨i,hi,e⟩|e)
        · exact ⟨i,by omega,e⟩
        · exact ⟨n,by omega,e⟩
  exact run 6 le_rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Arrays
