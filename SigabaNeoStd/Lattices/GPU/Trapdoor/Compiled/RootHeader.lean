import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootHeaderLaunch

/-!
# The header of the roots kernel

Every thread of `roots_kernel` loads the key pointer, derives its entry index
and its two selectors, computes its table entry with one of the two power
loops and stores it as the first word of its table slot. It then doubles the
selected prime and the entry and builds the float word whose approximate
reciprocal line 100 takes.

| lines | instructions |
| --- | --- |
| 0..12 | key pointer, entry index, exponent and selectors |
| 13..74 | the power loop of the selected prime |
| 75..85 | prime, table address and the 64-bit entry |
| 86 | store of the entry |
| 87..95 | doubled prime and doubled entry |
| 96..99 | float word of the doubled prime |
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Transform

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {pc : ℕ} {ρ : SymRegs} {C : List PInstr}

/-- A three-register instruction outside the fast path of `Block.eval`. -/
theorem alu3 {o : AluOp} {dst a b c : Reg} {x y z : UInt64} (h : Abs s pc ρ)
    (hc : (P.env t).code = C) (hi : C[pc]? = some (none,.alu o dst [.reg a,.reg b,.reg c]))
    (ar : 3 = o.arity) (ha : look ρ a = some x) (hb : look ρ b = some y)
    (hz : look ρ c = some z) (hu : o.unspec [x.toNat,y.toNat,z.toNat] = none) (v : UInt64)
    (he : o.apply [x.toNat,y.toNat,z.toNat] = v.toNat) :
    ∃ e, Lane P t R M N s e blank ∧ Abs e (pc+1) ((dst,v)::ρ) :=
  aluStep h hc hi ar [x.toNat,y.toNat,z.toNat]
    (by simp [TState.val,h.2.2 _ _ ha,h.2.2 _ _ hb,h.2.2 _ _ hz]) hu v he

/-- The registers that lines 13 to 99 keep. -/
def held (ptr i : ℕ) (a b : Bool) : SymRegs :=
  [(6,u ptr),(10,u i),(11,if b then 1 else 0),(16,if a then 1 else 0),(17,if a then 0 else 1)]

/-- Lines 0 to 12 from the special registers. -/
theorem selectors {ptr i : ℕ} {a b : Bool} {x y : UInt64}
    (hc : (P.env t).code = roots_kernel.body) (hw : (P.env t).window = 0) (hi : i < 1024)
    (arg : Load (P.env t) R M (.sp .param) 8 262144 (u ptr).toNat)
    (mad : low32 (x * 256 + y) = u i)
    (h : Abs s 0 [(0,256),(1,x),(2,y),(3,if b then 1 else 0),(4,if a then 1 else 0)]) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 13 ((15,u (if b then 2048-i else i))::held ptr i a b) := by
  obtain ⟨_,r₁,h₁⟩ := straight (R := R) (M := M) (N := N) h hc hw 6 [u ptr]
    [(3,if b then 1 else 0),(4,if a then 1 else 0),(6,u ptr),(10,u i)] rfl
    ⟨arg,rfl,rfl,rfl,congrArg some mad,trivial⟩
  obtain ⟨z,r₂,h₂⟩ := straight (R := R) (M := M) (N := N) h₁ hc hw 7 []
    ((15,u (if b then 2048-i else i))::held ptr i a b) rfl
    ⟨congrArg some (exponent b hi),rfl,rfl,rfl,rfl,congrArg some (selector a),trivial⟩
  exact ⟨z,r₁.before r₂,h₂⟩

/-- Line 13 selects the power loop. -/
theorem dispatch {a : Bool} (hc : (P.env t).code = roots_kernel.body)
    (h : Abs s 13 ((17,if a then 0 else 1)::ρ)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (if a then 14 else 45) ((17,if a then 0 else 1)::ρ) := by
  cases a
  · exact taken (R := R) (M := M) (N := N) h hc (dest := 45) (p := 17) (v := 1) rfl rfl
      (by decide)
  · exact fall (R := R) (M := M) (N := N) h hc (dest := 45) (p := 17) rfl rfl

/-- The registers before the store of line 86. -/
def stored (ptr i w : ℕ) (a b : Bool) : SymRegs :=
  [(6,u ptr),(10,u i),(17,if a then 0 else 1),(19,u w),(63,0),(64,u (modulus a)),
    (65,if b then 1 else 0),(66,if a then 1 else 0),
    (72,u (ptr + 32800*a.toNat + 16400*b.toNat + 8*i)),(73,u w)]

/-- Lines 75 to 85: the prime, the table address and the 64-bit entry. -/
theorem locate {ptr i w : ℕ} {a b : Bool} (hc : (P.env t).code = roots_kernel.body)
    (hw : (P.env t).window = 0) (hi : i < 1024) (hv : w < 2^32)
    (h : Abs s 75 ((19,u w)::held ptr i a b)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 86 (stored ptr i w a b) :=
  straight h hc hw 11 [] (stored ptr i w a b) rfl
    ⟨rfl,rfl,rfl,rfl,rfl,congrArg some (prime a),congrArg some (flag b),
      congrArg some (flag a),congrArg some (address a b hi),congrArg some (masked hv),trivial⟩

/-- The registers that the rest of the kernel reads after line 99. -/
def live (ptr i w : ℕ) (a b : Bool) : SymRegs :=
  [(6,u ptr),(10,u i),(17,if a then 0 else 1),(63,0),(65,if b then 1 else 0),
    (66,if a then 1 else 0),(72,u (ptr + 32800*a.toNat + 16400*b.toNat + 8*i)),
    (75,u (2*modulus a)),(79,u (2*modulus a)),(77,u (2*w)),(78,0),(80,0),
    (82,u (2*modulus a*2^32)),(86,divisor a)]

/-- Lines 87 to 99: the doubled prime, the doubled entry and the float word
of the doubled prime. -/
theorem doubles {ptr i w : ℕ} {a b : Bool} (hc : (P.env t).code = roots_kernel.body)
    (hw : (P.env t).window = 0) (hv : w < 2^31) (h : Abs s 87 (stored ptr i w a b)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 100 (live ptr i w a b) := by
  have hm := modulus_lt a
  obtain ⟨_,r₁,h₁⟩ := straight (R := R) (M := M) (N := N) h hc hw 1 []
    ((74,97)::stored ptr i w a b) rfl (by live)
  obtain ⟨_,r₂,h₂⟩ := alu3 (R := R) (M := M) (N := N) h₁ hc (a := 63) (b := 64) (c := 74)
    rfl rfl rfl rfl rfl rfl (u (2*modulus a)) (shiftHigh hm)
  obtain ⟨_,r₃,h₃⟩ := straight (R := R) (M := M) (N := N) h₂ hc hw 1 []
    ((76,u w)::(75,u (2*modulus a))::(74,97)::stored ptr i w a b) rfl
    ⟨congrArg some (low32_ofNat (by omega)),by live⟩
  obtain ⟨_,r₄,h₄⟩ := alu3 (R := R) (M := M) (N := N) h₃ hc (a := 63) (b := 76) (c := 74)
    rfl rfl rfl rfl rfl rfl (u (2*w)) (shiftHigh hv)
  obtain ⟨_,r₅,h₅⟩ := alu3 (R := R) (M := M) (N := N) h₄ hc (a := 76) (b := 63) (c := 74)
    rfl rfl rfl rfl rfl rfl 0 (shiftLow hv)
  obtain ⟨_,r₆,h₆⟩ := straight (R := R) (M := M) (N := N) h₅ hc hw 1 []
    ((79,u (2*modulus a))::(78,0)::(77,u (2*w))::(76,u w)::(75,u (2*modulus a))::(74,97)::
      stored ptr i w a b) rfl
    ⟨congrArg some (low32_ofNat (by omega)),by live⟩
  obtain ⟨_,r₇,h₇⟩ := alu3 (R := R) (M := M) (N := N) h₆ hc (a := 63) (b := 63) (c := 74)
    rfl rfl rfl rfl rfl rfl 0 rfl
  have field : insert64 (u (2*modulus a)) (low32 0) ((32 : UInt64).toNat % 256)
      ((32 : UInt64).toNat % 256) =
      u (2*modulus a*2^32) := by
    cases a <;> decide +kernel
  obtain ⟨_,r₈,h₈⟩ := straight (R := R) (M := M) (N := N) h₇ hc hw 4 []
    ((84,63)::(83,17185)::(82,u (2*modulus a*2^32))::(80,0)::(79,u (2*modulus a))::(78,0)::
      (77,u (2*w))::(75,u (2*modulus a))::stored ptr i w a b) rfl
    ⟨rfl,rfl,congrArg some field,by live⟩
  obtain ⟨_,r₉,h₉⟩ := alu3 (R := R) (M := M) (N := N) h₈ hc (a := 75) (b := 84) (c := 83)
    rfl rfl rfl rfl rfl rfl (divisor a) (permuted a)
  obtain ⟨z,r,hz⟩ := straight (R := R) (M := M) (N := N) h₉ hc hw 1 []
    (live ptr i w a b) rfl (by live)
  exact ⟨z,r₁.before (r₂.before (r₃.before (r₄.before (r₅.before (r₆.before
    (r₇.before (r₈.before (r₉.before r)))))))),hz⟩

variable {ptr : ℕ} {heap : List Alloc}

/-- From the launch to the approximate reciprocal of line 100. The only
store writes the table entry of the thread. -/
theorem header_run (t : Id) (fits : ptr + 65600 ≤ 2^64) {N : Mem} {W : WriteSet}
    (store : Store ((machine ptr heap).env t) N (.sp .global) 8 (base ptr t + 8*index t)
      («entry» t) W) :
    let P := machine ptr heap
    ∃ z, Lane P t Sum.argsOnly P.init N (P.env t).start z W ∧
      Abs z 100 [(6,u ptr),(10,u (index t)),(17,if aux t then 0 else 1),(63,0),
        (65,if inv t then 1 else 0),(66,if aux t then 1 else 0),(72,u (base ptr t + 8*index t)),
        (75,u (2*modulus (aux t))),(79,u (2*modulus (aux t))),(77,u (2*«entry» t)),(78,0),(80,0),
        (82,u (2*modulus (aux t)*2^32)),
        (86,if aux t then 1071120384 else 1072693248)] := by
  intro P
  have hc : (P.env t).code = roots_kernel.body := rfl
  have hw : (P.env t).window = 0 := window (args := [ptr]) (heap := heap) roots_kernel t
  have hi := index_lt t
  have hv := entry_lt t
  have hm := modulus_lt (aux t)
  have room := address_lt t fits
  obtain ⟨_,r₁,h₁⟩ := selectors (R := Sum.argsOnly) (M := P.init) (N := N) hc hw hi
    (pointer_load (heap := heap) t (by omega)) (mad t)
    (start (d := roots_kernel) (ptr := ptr) (heap := heap) t rfl)
  obtain ⟨_,r₂,h₂⟩ := dispatch (R := Sum.argsOnly) (M := P.init) (N := N) (a := aux t)
    (ρ := (15,u (if inv t then 2048-index t else index t))::held ptr (index t) (aux t) (inv t))
    hc (h₁.sub (Live.sub (by live)))
  obtain ⟨_,r₃,h₃⟩ := powers (P := P) (t := t) (R := Sum.argsOnly) (M := P.init) (N := N) hc hw
    hi (aux t) (inv t) (u ptr) _ (h₂.sub (Live.sub (by live)))
  obtain ⟨a,r₄,h₄⟩ := locate (R := Sum.argsOnly) (M := P.init) (N := N) (w := «entry» t) hc hw
    hi (by omega) h₃
  have put : Store (P.env t) N (.sp .global) 8
      (u (ptr + 32800*(aux t).toNat + 16400*(inv t).toNat + 8*index t)).toNat
      (u («entry» t)).toNat W := by
    rw [toNat_ofNat_lt (by unfold base at room; omega),toNat_ofNat_lt (by omega)]
    exact store
  obtain ⟨b,w₁,h₅⟩ := block (P := P) (t := t) (R := blank) (M := P.init) (N := N) h₄ hc hw 1
    [] [W] (stored ptr (index t) («entry» t) (aux t) (inv t)) rfl (fun _ _ e => e)
    ⟨put,by live⟩
  obtain ⟨z,r₅,hz⟩ := doubles (R := blank) (M := P.init) (N := N) hc hw (by omega) h₅
  have wr : written [W] = W := by funext l; simp [written,blank]
  rw [wr] at w₁
  exact ⟨z,(r₁.before (r₂.before (r₃.before r₄))).publish (w₁.after r₅ (fun _ _ e => e)),
    hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots
