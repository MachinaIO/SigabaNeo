import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixLoads

/-!
# Step rules for the output of raw_matrix_mul_kernel

The last block of the kernel sums four partial residues, optionally adds a word of
an addend matrix and stores the result. This file collects what its lines need:
arithmetic runs and loads on a closed register list, the compiled modular addition,
and the addresses of the shared partials and of the two parameter views.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {C : List PInstr} {pc : ℕ} {A B σ : SymRegs}

/-! ## Runs on a closed register list -/

/-- Lines `pc` to `pc+n-1` of `C` on an accepted arithmetic run from the registers
`A`, keeping the registers `B` of its result. -/
theorem arith (h : Abs s pc A) (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (n : ℕ) (B σ : SymRegs) (len : ((C.drop pc).take n).length = n)
    (he : Roots.exec ((C.drop pc).take n) A = some σ) (live : Live σ B) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+n) B := by
  obtain ⟨z,lane,hz⟩ := Roots.run (R := R) (M := M) (N := N) hc hw h (fun j hj => by
    rw [List.getElem_take, List.getElem_drop]
    exact List.getElem?_eq_getElem _) he
  rw [len] at hz
  exact ⟨z,lane,hz.sub live.sub⟩

/-- One scalar load through any address operand, followed by `n` lines of accepted
arithmetic, keeping the registers `B` of the result. -/
theorem ldVia {sp : Win} {w d : ℕ} {a : Src ℕ} {x v : UInt64}
    (h : Abs s pc A) (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (hl : Load (P.env t) R M sp w x.toNat v.toNat)
    (hi : C[pc]? = some (none,.ld .weak sp w [d] a)) (hx : src A a = some x)
    (n : ℕ) (B σ : SymRegs) (len : ((C.drop (pc+1)).take n).length = n)
    (he : Roots.exec ((C.drop (pc+1)).take n) ((d,v)::A) = some σ) (live : Live σ B) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1+n) B := by
  have now : (P.env t).code[s.pc]? = some (none,.ld .weak sp w [d] a) := by
    rw [hc,h.2.1,hi]
  obtain ⟨z,lz,hz⟩ := arith (R := R) (M := M) (N := N) (h.set d v) hc hw n B σ len he live
  exact ⟨z,(Lane.load h.1 now (src_ok h hw hx) hl).before lz,hz⟩

/-- The sign extension of the accumulate flag, a byte that is zero or one. -/
theorem widenFlag {r : ℕ} (acc : Bool) (h : Abs s pc A) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0)
    (hi : C[pc]? = some (none,.alu (.cvt 16 8 true) r [.reg r]))
    (hr : look A r = some (u acc.toNat)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((r,u acc.toNat)::A) := by
  have hs : sources A [.reg r] = some [u acc.toNat] := by
    change (look A r).bind _ = _
    rw [hr]
    rfl
  refine aluStep h hc hi rfl _ (sources_ok h hw hs).1 rfl _ ?_
  cases acc <;> rfl

/-- The test of the sign-extended accumulate flag against zero. -/
theorem flagTest (acc : Bool) :
    (if (u acc.toNat).toNat % 2^16 = (u 0).toNat % 2^16 then (1 : UInt64) else 0) =
      if acc then 0 else 1 := by
  cases acc <;> rfl

theorem flag_toNat (acc : Bool) : (u acc.toNat).toNat = acc.toNat := by
  cases acc <;> rfl

/-! ## The compiled modular addition -/

/-- `x + y` with one conditional subtraction of `p`, as the six compiled lines
`add`, `setp.lt`, `setp.ge`, `or`, `selp` and `sub` compute it. -/
def addMod (x y p : UInt64) : UInt64 :=
  (x + y) - (if ((if (x + y).toNat < x.toNat then (1 : UInt64) else 0) |||
    (if p.toNat ≤ (x + y).toNat then 1 else 0)) &&& 1 = 0 then 0 else p)

theorem addMod_eq {x y p : ℕ} (hp : p < 2^31) (hx : x < p) (hy : y < p) :
    addMod (u x) (u y) (u p) = u ((x+y) % p) := by
  have e : u x + u y = u (x+y) := (UInt64.ofNat_add _ _).symm
  unfold addMod
  rw [e, toNat_ofNat_lt (n := x+y) (by omega), toNat_ofNat_lt (n := x) (by omega),
    toNat_ofNat_lt (n := p) (by omega), ite_eq_right (show ¬ x+y < x by omega)]
  by_cases h : p ≤ x+y
  · rw [ite_eq_left h, ite_eq_right (show ¬ ((0 : UInt64) ||| 1) &&& 1 = 0 by decide),
      Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub, toNat_ofNat_lt (n := x+y) (by omega),
      toNat_ofNat_lt (n := p) (by omega), toNat_ofNat_lt (n := x+y-p) (by omega)]
    omega
  · rw [ite_eq_right h, ite_eq_left (show ((0 : UInt64) ||| 0) &&& 1 = 0 by decide),
      Nat.mod_eq_of_lt (by omega)]
    exact UInt64.sub_zero _

/-! ## Addresses -/

/-- The 32-bit address of the first partial of a lane in the shared tile. -/
theorem tile {lane : ℕ} (h : lane < 64) : low32 (u 1024 + u (8*lane)) = u (1024+8*lane) := by
  rw [← UInt64.ofNat_add, low32_ofNat (by omega)]

/-- The address of a later partial of the same lane. -/
theorem slot {lane : ℕ} (h : lane < 64) (j : ℕ) (hj : j ≤ 1536) :
    (low32 (off (u (1024+8*lane)) j)).toNat = 1024+8*lane+j := by
  rw [off_eq, ← UInt64.ofNat_add, low32_ofNat (by omega), toNat_ofNat_lt (by omega)]

/-- The parameter offset of the view of limb `limb` in the block at `base`. -/
theorem view {limb : ℕ} (base : ℕ) (h : limb < 2^32) :
    u base + low32 (u limb) * u 48 = u (base+48*limb) := by
  rw [low32_ofNat h, ← UInt64.ofNat_mul, ← UInt64.ofNat_add, Nat.mul_comm limb 48]

/-- A field of a view above its base register. -/
theorem ahead {base : ℕ} (hb : base+40 < 2^64) (j : ℕ) (hj : j ≤ 40) :
    (off (u base) j).toNat = base+j := by
  rw [off_eq, UInt64.toNat_add, toNat_ofNat_lt (n := base) (by omega),
    toNat_ofNat_lt (n := j) (by omega), Nat.mod_eq_of_lt (by omega)]

/-- A field of a view below a register that points 40 bytes past its base, as the
destination view is addressed with negative displacements. -/
theorem back {base i j : ℕ} (hb : base+40 < 2^64) (h : i+j = 40) :
    (u (base+40) - u j).toNat = base+i := by
  rw [UInt64.toNat_sub, toNat_ofNat_lt hb, toNat_ofNat_lt (n := j) (by omega)]
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
