import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootPower
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootSeed
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SharedLaunch

/-!
# The launch of the roots kernel

`roots_kernel` runs on a grid of 4 by 2 by 2 blocks of 256 threads with one
pointer to the key. The x axis and the thread number give the entry index,
the y axis selects the auxiliary prime and the z axis the inverse table. Each
of the four tables starts 16400 bytes after the previous one.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Transform

abbrev Id := Lanes 256 4 2 2

def launch (ptr : ℕ) (heap : List Alloc) : KLaunch := shape 256 4 2 2 [ptr] heap

abbrev machine (ptr : ℕ) (heap : List Alloc) := (launch ptr heap).prog roots_kernel

/-- The entry index of a thread. -/
def index (t : Id) : ℕ := t.1.val % 4 * 256 + t.2.val

/-- Whether a thread computes for the auxiliary prime. -/
def aux (t : Id) : Bool := decide (t.1.val / 4 % 2 = 1)

/-- Whether a thread fills an inverse table. -/
def inv (t : Id) : Bool := decide (t.1.val / 8 = 1)

/-- The address of the table that a thread fills. -/
def base (ptr : ℕ) (t : Id) : ℕ := ptr + 32800*(aux t).toNat + 16400*(inv t).toNat

/-- The power in entry `i` of the table of a prime and a direction. -/
def power (a b : Bool) (i : ℕ) : ℕ :=
  if a then auxTable.entry (!b) i else mainTable.entry (!b) i

theorem power_lt (a b : Bool) {i : ℕ} (hi : i < 1024) : power a b i < modulus a := by
  cases a
  · exact mainTable.entry_lt _ hi
  · exact auxTable.entry_lt _ hi

/-- The table entry that a thread computes. -/
def «entry» (t : Id) : ℕ :=
  power (aux t) (inv t) (index t)

theorem index_lt (t : Id) : index t < 1024 := by
  have := t.2.isLt
  unfold index
  omega

theorem entry_lt (t : Id) : «entry» t < modulus (aux t) := power_lt _ _ (index_lt t)

theorem modulus_lt (b : Bool) : modulus b < 2^31 := by
  cases b <;> decide

theorem address_lt {ptr : ℕ} (t : Id) (fits : ptr + 65600 ≤ 2^64) :
    base ptr t + 8*index t + 8 ≤ 2^64 := by
  have := index_lt t
  have ha : (aux t).toNat ≤ 1 := Bool.toNat_le _
  have hb : (inv t).toNat ≤ 1 := Bool.toNat_le _
  unfold base
  omega

/-! ## The first state -/

/-- The special registers at the launch. -/
def boot (t : Id) : SymRegs :=
  [(0,256),(1,u (t.1.val % 4)),(2,u t.2.val),(3,if inv t then 1 else 0),
    (4,if aux t then 1 else 0)]

variable {ptr : ℕ} {heap : List Alloc}

theorem start {d : KDecoded} (t : Id)
    (hd : d.sregs = [.ntid .x,.ctaid .x,.tid .x,.ctaid .z,.ctaid .y]) :
    Abs (((launch ptr heap).prog d).env t).start 0 (boot t) := by
  rcases d with ⟨body,regs,vars,e,dirs,p,q,g⟩
  change regs = _ at hd
  subst regs
  have hc := t.1.isLt
  refine ⟨rfl,rfl,?_⟩
  intro r v h
  match r with
  | 0 =>
    have e : (256 : UInt64) = v := Option.some.inj h
    rw [← e]
    rfl
  | 1 =>
    have e : u (t.1.val%4) = v := Option.some.inj h
    rw [← e,toNat_ofNat_lt (by omega)]
    rfl
  | 2 =>
    have e : u t.2.val = v := Option.some.inj h
    rw [← e,toNat_ofNat_lt (by omega)]
    conv_rhs => rw [← Nat.mod_eq_of_lt t.2.isLt]
    rfl
  | 3 =>
    have e : (if inv t then (1 : UInt64) else 0) = v := Option.some.inj h
    have hz : t.1.val/8 = 0 ∨ t.1.val/8 = 1 := by omega
    rw [← e]
    change some (t.1.val/(4*2)) = _
    unfold inv
    rcases hz with z|z <;> rw [show t.1.val/(4*2) = t.1.val/8 from rfl,z] <;> rfl
  | 4 =>
    have e : (if aux t then (1 : UInt64) else 0) = v := Option.some.inj h
    have hz : t.1.val/4%2 = 0 ∨ t.1.val/4%2 = 1 := by omega
    rw [← e]
    change some (t.1.val/4%2) = _
    unfold aux
    rcases hz with z|z <;> rw [z] <;> rfl
  | _+5 => cases h

theorem pointer_load (t : Id) (hp : ptr < 2^64) :
    NativeParam 256 4 2 2 roots_kernel [ptr] heap t Sum.argsOnly 262144 ptr :=
  arg0 (a := ⟨0,0,ptr⟩) (n₁ := "_ZN6sigaba4mp1212roots_kernelEPNS0_3KeyE_param_0")
    (rest := []) t hp (fun _ _ => trivial) rfl rfl

/-! ## Words of the header -/

theorem mad (t : Id) : low32 (u (t.1.val%4) * 256 + u t.2.val) = u (index t) := by
  have := index_lt t
  unfold index at *
  change low32 (u _ * u 256 + u _) = _
  rw [← UInt64.ofNat_mul,← UInt64.ofNat_add,low32_ofNat (by omega)]

theorem exponent (b : Bool) {i : ℕ} (hi : i < 1024) :
    (if (if (if b then (1 : UInt64) else 0).toNat % 2^32 = 0 % 2^32 then (1 : UInt64) else 0) = 0
      then low32 (2048 - u i) else u i) = u (if b then 2048-i else i) := by
  cases b
  · rfl
  · change low32 (u 2048 - u i) = u (2048-i)
    rw [← UInt64.ofNat_sub (by omega),low32_ofNat (by omega)]

theorem selector (b : Bool) :
    (if (if b then (1 : UInt64) else 0).toNat % 2^32 = 0 % 2^32 then (1 : UInt64) else 0) =
      if b then 0 else 1 := by
  cases b <;> rfl

theorem prime (b : Bool) :
    (if (if b then (0 : UInt64) else 1) = 0 then (1811939329 : UInt64) else 2013265921) =
      u (modulus b) := by
  cases b <;> rfl

theorem flag (b : Bool) : low32 (if b then (1 : UInt64) else 0) = if b then 1 else 0 := by
  cases b <;> rfl

theorem address (a b : Bool) {i : ℕ} (hi : i < 1024) :
    u ptr + wide (if a then (1 : UInt64) else 0) (u 32800) +
      wide (if b then (1 : UInt64) else 0) (u 16400) + wide (u i) (u 8) =
        u (ptr + 32800*a.toNat + 16400*b.toNat + 8*i) := by
  rw [show (if a then (1 : UInt64) else 0) = u a.toNat by cases a <;> rfl,
    show (if b then (1 : UInt64) else 0) = u b.toNat by cases b <;> rfl,
    stride (by cases a <;> decide) (by decide),stride (by cases b <;> decide) (by decide),
    stride (by omega : i < 2^32) (by decide),← UInt64.ofNat_add,← UInt64.ofNat_add,
    ← UInt64.ofNat_add]

theorem masked {w : ℕ} (hw : w < 2^32) : u w &&& 4294967295 = u w := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and,toNat_ofNat_lt (by omega)]
  change w &&& 2^32-1 = w
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hw]

/-! ## The funnel shifts and the byte permutation -/

theorem shiftHigh {w : ℕ} (hw : w < 2^31) :
    (AluOp.shf false false).apply [(0 : UInt64).toNat,(u w).toNat,(97 : UInt64).toNat] =
      (u (2*w)).toNat := by
  rw [toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega)]
  change (0 % 2^32 + 2^32*(w % 2^32)) * 2 / 2^32 % 2^32 = 2*w
  omega

theorem shiftLow {w : ℕ} (hw : w < 2^31) :
    (AluOp.shf false false).apply [(u w).toNat,(0 : UInt64).toNat,(97 : UInt64).toNat] =
      (0 : UInt64).toNat := by
  rw [toNat_ofNat_lt (by omega)]
  change (w % 2^32 + 2^32*(0 % 2^32)) * 2 / 2^32 % 2^32 = 0
  omega

/-- The float word whose reciprocal line 100 takes. -/
def divisor (b : Bool) : UInt64 := if b then 1071120384 else 1072693248

theorem permuted (b : Bool) :
    AluOp.prmt.apply [(u (2*modulus b)).toNat,(63 : UInt64).toNat,(17185 : UInt64).toNat] =
      (divisor b).toNat := by
  cases b <;> decide +kernel

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots
