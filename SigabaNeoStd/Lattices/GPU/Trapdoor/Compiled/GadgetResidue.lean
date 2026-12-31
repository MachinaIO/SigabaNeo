import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetLiftFix

/-!
# The residue of a signed digit in gadget_kernel

The output loop of gadget_kernel stores each digit of a column modulo 2013265921. A digit
is a signed 64-bit word, and the compiled code reduces it as `((x % q) + q) % q` with two
multiplications by the reciprocal 4919131750545854593, which is `2^93 / q` rounded up. The
first reduction truncates toward zero, so it shifts the high word arithmetically and adds
its sign bit. The second works on a nonnegative word and shifts logically.

The thirteen instructions after the load of a digit are the same at each of the four
digits of an iteration, up to their register numbers. This file holds them as a list over
the register of the digit, their arithmetic on a digit of magnitude at most 1024, and the
lane that runs them. The load, the store and the rest of the loop are not treated here.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Residue
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open LiftFix (Words word exec exec_sound targets Holds lo)
open Sum.DecisionFirst.FP (look_mem)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## Arithmetic -/

/-- The quotient estimate of a word by the modulus: the high word of the product with the
reciprocal, shifted by 29 bits, arithmetically when `sg`, plus its sign bit. -/
def quotient (x : ℕ) (sg : Bool) : ℕ :=
  (AluOp.add 64).apply
    [(AluOp.shr 64 sg).apply [(AluOp.mulHi 64 true).apply [x,4919131750545854593],29],
     (AluOp.shr 64 false).apply [(AluOp.mulHi 64 true).apply [x,4919131750545854593],63]]

/-- A word less its quotient estimate times the modulus. -/
def remainder (x : ℕ) (sg : Bool) : ℕ :=
  (AluOp.sub 64).apply [x,(AluOp.mulLo 64).apply [quotient x sg,2013265921]]

/-- The two reductions of a word with the modulus added in between. -/
def residue (x : ℕ) : ℕ :=
  remainder ((AluOp.add 64).apply [remainder x true,2013265921]) false

/-- The reciprocal is positive as a signed word. -/
theorem magic : Lachesis.toInt 64 4919131750545854593 = 4919131750545854593 := by decide

/-- The signed reading of the word of a 64-bit integer. -/
theorem signed {x : ℤ} (hx : -2^63 ≤ x ∧ x < 2^63) : Lachesis.toInt 64 (lo x) = x := by
  unfold Lachesis.toInt lo ofInt
  split <;> omega

/-- The first reduction keeps a digit: its quotient estimate is zero. -/
theorem first {d : ℤ} (hd : -1024 ≤ d ∧ d ≤ 1024) : remainder (lo d) true = lo d := by
  have m63 : Nat.min (63 % 2^32) 64 = 63 := by decide
  have m29 : Nat.min (29 % 2^32) 64 = 29 := by decide
  obtain ⟨H,hH⟩ : ∃ H : ℤ, H = d * 4919131750545854593 / 2^64 := ⟨_,rfl⟩
  have bH : -274 ≤ H ∧ H ≤ 274 := by omega
  have sH : Lachesis.toInt 64 (ofInt 64 H) = H := signed (by omega)
  have word : ∃ n : ℕ, ofInt 64 H = n ∧
      ((0 ≤ H ∧ n ≤ 274) ∨ (H < 0 ∧ 2^64 - 274 ≤ n ∧ n < 2^64)) := by
    by_cases c : 0 ≤ H
    · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le c
      exact ⟨n,by unfold ofInt; omega,Or.inl (by omega)⟩
    · obtain ⟨n,hn⟩ : ∃ n : ℕ, (n:ℤ) = H + 2^64 := ⟨(H + 2^64).toNat,by omega⟩
      obtain rfl : H = n - 2^64 := by omega
      exact ⟨n,by unfold ofInt; omega,Or.inr (by omega)⟩
  obtain ⟨n,en,bn⟩ := word
  have top : ofInt 64 H % 2^64 / 2^63 = if H < 0 then 1 else 0 := by
    rw [en]
    split <;> omega
  have low : ofInt 64 (H / 2^29) = if H < 0 then 2^64 - 1 else 0 := by
    by_cases c : H < 0
    · rw [ite_eq_left c,show H / 2^29 = -1 by omega]
      rfl
    · rw [ite_eq_right c,show H / 2^29 = 0 by omega]
      rfl
  have q0 : quotient (lo d) true = 0 := by
    simp only [quotient,AluOp.apply,Lachesis.product,ite_true,signed (x := d) (by omega),magic,
      ← hH,sH,m63,m29,Bool.false_eq_true,ite_false,Nat.shiftRight_eq_div_pow,top,low]
    split <;> rfl
  rw [remainder,q0]
  simp only [AluOp.apply,lo,ofInt]
  omega

/-- The second reduction is the remainder of a word below twice the modulus. -/
theorem second {y : ℕ} (hy : y < 2*2013265921) : remainder y false = y % 2013265921 := by
  have m63 : Nat.min (63 % 2^32) 64 = 63 := by decide
  have m29 : Nat.min (29 % 2^32) 64 = 29 := by decide
  obtain ⟨h,hh⟩ : ∃ h : ℕ, h = y * 4919131750545854593 / 2^64 := ⟨_,rfl⟩
  obtain ⟨k,hk⟩ : ∃ k : ℕ, k = y / 2013265921 := ⟨_,rfl⟩
  have bh : h < 2^31 := by omega
  have hm : h % 2^64 = h := Nat.mod_eq_of_lt (by omega)
  have top : h / 2^63 = 0 := by omega
  have low : h / 2^29 = k := by omega
  have bk : k = 0 ∨ k = 1 := by omega
  have ch : ((y:ℤ) * 4919131750545854593 / 2^64) = (h:ℤ) := by
    rw [hh]
    norm_cast
  have eh : ofInt 64 (h:ℤ) = h := by
    unfold ofInt
    omega
  have sy : Lachesis.toInt 64 y = y := by
    unfold Lachesis.toInt
    split <;> omega
  simp only [remainder,quotient,AluOp.apply,Lachesis.product,ite_true,sy,magic,ch,eh,
      m63,m29,Bool.false_eq_true,ite_false,Nat.shiftRight_eq_div_pow,hm,top,low]
  clear sy ch eh top low hh bh hm
  unfold ofInt
  rcases bk with rfl | rfl <;> omega

/-- The compiled reduction of the word of a digit is the digit modulo 2013265921. -/
theorem residue_eq {d : ℤ} (hd : -1024 ≤ d ∧ d ≤ 1024) :
    residue (lo d) = (d % 2013265921).toNat := by
  rw [residue,first hd]
  have e : (AluOp.add 64).apply [lo d,2013265921] = (d + 2013265921).toNat := by
    simp only [AluOp.apply,lo,ofInt]
    omega
  rw [e,second (by omega)]
  omega

/-! ## The instructions -/

/-- The thirteen instructions after the load of a digit into register `a`. They write
registers `a + 1` to `a + 13`, and the residue arrives in register `a + 13`. -/
def segment (a : ℕ) : List PInstr :=
  [(none,.alu (.mulHi 64 true) (a+1) [.reg a,.imm 4919131750545854593]),
   (none,.alu (.shr 64 false) (a+2) [.reg (a+1),.imm 63]),
   (none,.alu (.shr 64 true) (a+3) [.reg (a+1),.imm 29]),
   (none,.alu (.add 64) (a+4) [.reg (a+3),.reg (a+2)]),
   (none,.alu (.mulLo 64) (a+5) [.reg (a+4),.imm 2013265921]),
   (none,.alu (.sub 64) (a+6) [.reg a,.reg (a+5)]),
   (none,.alu (.add 64) (a+7) [.reg (a+6),.imm 2013265921]),
   (none,.alu (.mulHi 64 true) (a+8) [.reg (a+7),.imm 4919131750545854593]),
   (none,.alu (.shr 64 false) (a+9) [.reg (a+8),.imm 63]),
   (none,.alu (.shr 64 false) (a+10) [.reg (a+8),.imm 29]),
   (none,.alu (.add 64) (a+11) [.reg (a+10),.reg (a+9)]),
   (none,.alu (.mulLo 64) (a+12) [.reg (a+11),.imm 2013265921]),
   (none,.alu (.sub 64) (a+13) [.reg (a+7),.reg (a+12)])]

/-- The segment at register `a` runs on every word and leaves its residue in register
`a + 13`. It holds by evaluation at each register number. -/
def Runs (a : ℕ) : Prop :=
  ∀ x, ∃ τ, exec (segment a) [(a,x)] = some τ ∧ word τ (a+13) = some (residue x)

/-- The instruction list carries the segment of register `a` at `pc`. -/
def Code (C : List PInstr) (pc a : ℕ) : Prop := (C.drop pc).take 13 = segment a

/-- Read the segment from the instruction list. -/
theorem Code.read {C : List PInstr} {pc a : ℕ} (K : Code C pc a) :
    ∀ j (hj : j < (segment a).length), C[pc+j]? = some (segment a)[j] := by
  intro j hj
  have lt : j < 13 := hj
  rw [← List.getElem?_eq_getElem hj,← K,List.getElem?_take,ite_eq_left lt,List.getElem?_drop]

/-! ## Lanes -/

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {pc a : ℕ} {C : List PInstr} {d : ℤ}

/-- The segment at `pc` on the word of a digit `d` in register `a`: the lane reaches
`pc + 13` with `d` modulo 2013265921 in register `a + 13`, and it keeps every register
outside `a + 1` to `a + 13`. -/
theorem run (ok : Runs a) (hc : (P.env t).code = C)
    (code : ∀ j (hj : j < (segment a).length), C[pc+j]? = some (segment a)[j])
    (hd : -1024 ≤ d ∧ d ≤ 1024) (fault : s.fault = false) (at_pc : s.pc = pc)
    (ha : s.regs a = some (ofInt 64 d)) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = pc+13 ∧
      z.regs (a+13) = some (d % 2013265921).toNat ∧
      ∀ r, r ≤ a ∨ a+13 < r → z.regs r = s.regs r := by
  obtain ⟨τ,e,w⟩ := ok (lo d)
  have start : Holds s pc [(a,lo d)] := ⟨fault,at_pc,fun r v k => by
    unfold word at k
    cases eb : Nat.beq a r <;> rw [eb] at k
    · cases k
    · obtain rfl := Nat.eq_of_beq_eq_true eb
      cases k
      exact ha⟩
  obtain ⟨z,lane,hz,keep⟩ := exec_sound (R := R) (M := M) (N := N) hc (segment a) start code e
  refine ⟨z,lane,hz.fault,hz.pc,?_,fun r hr => keep r ?_⟩
  · rw [← residue_eq hd]
    exact hz.regs _ _ w
  · intro mem
    simp only [segment,targets,List.mem_cons,List.not_mem_nil,or_false] at mem
    omega

/-- The segment on a list of 64-bit registers that it does not write. -/
theorem abs {ρ : SymRegs} (ok : Runs a) (hc : (P.env t).code = C)
    (code : ∀ j (hj : j < (segment a).length), C[pc+j]? = some (segment a)[j])
    (hd : -1024 ≤ d ∧ d ≤ 1024) (hρ : ∀ e ∈ ρ, e.1 ≤ a ∨ a+13 < e.1)
    (ha : look ρ a = some (UInt64.ofNat (ofInt 64 d))) (hs : Abs s pc ρ) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (pc+13) ((a+13,UInt64.ofNat (d % 2013265921).toNat)::ρ) := by
  have word_lt : ofInt 64 d < 2^64 := by unfold ofInt; omega
  obtain ⟨z,lane,fault,at_pc,res,keep⟩ := run (R := R) (M := M) (N := N) ok hc code hd hs.1
    hs.2.1 (by rw [hs.2.2 _ _ ha,toNat_ofNat_lt word_lt])
  refine ⟨z,lane,fault,at_pc,fun r v k => ?_⟩
  unfold look at k
  cases eb : Nat.beq (a+13) r <;> rw [eb] at k
  · obtain ⟨c,hc',rfl⟩ := look_mem k
    rw [keep _ (hρ c hc')]
    exact hs.2.2 _ _ k
  · obtain rfl := Nat.eq_of_beq_eq_true eb
    cases k
    rw [toNat_ofNat_lt (by omega)]
    exact res

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Residue
