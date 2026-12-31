import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteEntryRound

/-!
# Lane setup of the tape reads of `gadget_kernel`

Instructions 217 to 224 prepare the sampling rounds of a lane. They read
`tid.x` from register 11, the row index from register 21 and the output
pointer from register 7. They leave the lane offset `tid.x%8` in register
187, the byte mask of the eight lanes of the coefficient inside their warp
in register 190, the address of the output row in register 192 and the
round counter zero in register 193.

A lane in round `k` with lane offset `l` uses attempt `k+l`. Attempts below
896 are on the tape, and attempt `a` of coefficient `c` is the 64-bit word
`a*1024+c`. This file also holds the word arithmetic of that address.

`setup` applies to any machine that runs the decoded body and to any state at
instruction 217 that holds the three operands. Every register outside 186 to
193 keeps the value listed before.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Read
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open White.Entry (held unheld look_skip)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {ρ : SymRegs} {k l c a i tid row out coins : ℕ}

/-- Number of attempts that the tape holds for one coefficient. -/
def attempts := 896

/-- Index of the 64-bit tape word of coefficient `c` in round `k` on the lane
with offset `l`. -/
def index (c k l : ℕ) := (k+l)*1024+c

/-- The attempt of the lane lies on the tape. -/
def Valid (k l : ℕ) := k+l < attempts

instance : Decidable (Valid k l) := inferInstanceAs (Decidable (_ < _))

theorem index_lt (hv : Valid k l) (hc : c < 1024) : index c k l < attempts*1024 := by
  unfold Valid attempts at *
  unfold index
  omega

/-- A tape word determines the coefficient and the attempt. -/
theorem index_inj {c' k' l' : ℕ} (hc : c < 1024) (hc' : c' < 1024)
    (h : index c k l = index c' k' l') : c = c' ∧ k+l = k'+l' := by
  unfold index at h
  omega

/-! ## Word arithmetic -/

theorem andWord {x b : ℕ} (hx : x < 2^32) (hb : b ≤ 32) :
    low32 (u x &&& u (2^b-1)) = u (x % 2^b) := by
  have pow : 2^b ≤ 2^32 := Nat.pow_le_pow_right (by decide) hb
  have pos : 0 < 2^b := Nat.pow_pos (by decide)
  rw [low32,UInt64.toNat_and,toNat_ofNat_lt (show x < 2^64 by omega),
    toNat_ofNat_lt (show 2^b-1 < 2^64 by omega),Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ pos) pow)]

theorem diffWord {x y : ℕ} (hx : x < 2^32) (hy : y ≤ x) : low32 (u x - u y) = u (x-y) := by
  rw [low32,UInt64.toNat_sub,toNat_ofNat_lt (show x < 2^64 by omega),
    toNat_ofNat_lt (show y < 2^64 by omega)]
  congr 1
  omega

theorem maskWord {d : ℕ} (hd : d ≤ 24) : shl32 (UInt64.ofNat 255) (u d) = u (255*2^d) := by
  have pow : 2^d ≤ 2^24 := Nat.pow_le_pow_right (by decide) hd
  rw [shl32,toNat_ofNat_lt (show d < 2^64 by omega),Nat.mod_eq_of_lt (show d < 2^32 by omega),
    show d.min 32 = d from Nat.min_eq_left (show d ≤ 32 by omega)]
  change u (255 <<< d % 2^32) = _
  rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]

theorem scaleWord (i : ℕ) : shl64 (u i) (UInt64.ofNat 3) = u (8*i) := by
  rw [shl64]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat',UInt64.toNat_ofNat']
  change (i % 2^64) <<< 3 % 2^64 % 2^64 = 8*i % 2^64
  rw [Nat.shiftLeft_eq]
  omega

theorem sumWord (h : k+l < 2^32) : low32 (u k + u l) = u (k+l) := by
  rw [← UInt64.ofNat_add,low32_ofNat h]

theorem nextWord (h : a+1 < 2^32) : low32 (u a + UInt64.ofNat 1) = u (a+1) := by
  rw [← UInt64.ofNat_add,low32_ofNat h]

/-- The range test of instructions 227 and 2681 on attempt `a`. -/
theorem flagWord (h : a+1 < 2^32) :
    (if (UInt64.ofNat 896).toNat % 2^32 < (u (a+1)).toNat % 2^32 then (1 : UInt64) else 0) =
      if a < attempts then 0 else 1 := by
  rw [toNat_ofNat_lt (show a+1 < 2^64 by omega),Nat.mod_eq_of_lt h]
  change (if 896 < a+1 then (1 : UInt64) else 0) = _
  unfold attempts
  by_cases v : a < 896
  · rw [ite_eq_left v,ite_eq_right (by omega)]
  · rw [ite_eq_right v,ite_eq_left (by omega)]

theorem shiftWord (h : a < 2^22) : shl32 (u a) (UInt64.ofNat 10) = u (a*1024) := by
  rw [shl32,toNat_ofNat_lt (show a < 2^64 by omega)]
  change u (a <<< 10 % 2^32) = _
  rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]

/-! ## Instructions 217 to 224 -/

/-- Offset of the lane among the eight lanes of its coefficient. -/
def offset (tid : ℕ) := tid%8

/-- Bit position of the first lane of the coefficient inside its warp. -/
def shift (tid : ℕ) := tid%32-tid%8

theorem offset_lt (tid : ℕ) : offset tid < 8 := Nat.mod_lt _ (by decide)

theorem shift_eq (tid : ℕ) : shift tid = 8*(tid%32/8) := by
  unfold shift
  omega

/-- The registers that the setup reads. -/
def inputs (out row tid : ℕ) : SymRegs := [(11,u tid),(21,u row),(7,u out)]

/-- Registers 186 to 193 after the setup. Register 193 is the round counter. -/
def prepared (out row tid : ℕ) : SymRegs :=
  [(193,0),(192,addPtr out (8*row)),(191,u (8*row)),(190,u (255*2^shift tid)),(189,255),
    (188,u (shift tid)),(187,u (offset tid)),(186,u (tid%32))]

private def raw (out row tid : ℕ) : SymRegs :=
  [(193,UInt64.ofNat 0),(192,u out + shl64 (u row) (UInt64.ofNat 3)),
    (191,shl64 (u row) (UInt64.ofNat 3)),
    (190,shl32 (UInt64.ofNat 255)
      (low32 (low32 (u tid &&& UInt64.ofNat 31) - low32 (u tid &&& UInt64.ofNat 7)))),
    (189,UInt64.ofNat 255),
    (188,low32 (low32 (u tid &&& UInt64.ofNat 31) - low32 (u tid &&& UInt64.ofNat 7))),
    (187,low32 (u tid &&& UInt64.ofNat 7)),(186,low32 (u tid &&& UInt64.ofNat 31))]

private theorem raw_eq (ht : tid < 2^32) : raw out row tid = prepared out row tid := by
  have warp : low32 (u tid &&& UInt64.ofNat 31) = u (tid%32) := andWord (b := 5) ht (by decide)
  have lane : low32 (u tid &&& UInt64.ofNat 7) = u (tid%8) := andWord (b := 3) ht (by decide)
  have diff : low32 (u (tid%32) - u (tid%8)) = u (shift tid) :=
    diffWord (by omega) (by omega)
  have mask : shl32 (UInt64.ofNat 255) (u (shift tid)) = u (255*2^shift tid) :=
    maskWord (by unfold shift; omega)
  rw [raw,warp,lane,diff,mask,scaleWord]
  rfl

/-- The setup keeps the registers outside 186 to 193 as listed before. -/
theorem prepared_keep {r : ℕ} (hr : r < 186 ∨ 193 < r) :
    look (prepared out row tid ++ ρ) r = look ρ r := by
  simp only [prepared,List.cons_append,List.nil_append]
  rw [look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega),
    look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega)]

/-- Registers held before a step stay held when the step keeps them. -/
theorem Live.keep {σ : SymRegs} : ∀ {A : SymRegs}, Live ρ A →
    (∀ x ∈ A, look σ x.1 = look ρ x.1) → Live σ A
  | [], _, _ => trivial
  | (_,_) :: _, ⟨now,rest⟩, same =>
    ⟨(same _ List.mem_cons_self).trans now,
      Live.keep rest fun x hx => same x (List.mem_cons_of_mem _ hx)⟩

/-- Instructions 217 to 224 from any state holding the three operands. -/
theorem setup (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (ht : tid < 2^32) (h : Abs s 217 ρ) (live : Live ρ (inputs out row tid)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 225 (prepared out row tid ++ ρ) := by
  have he : Roots.exec ((gadget_kernel.body.drop 217).take 8) (inputs out row tid) =
      some (raw out row tid ++ inputs out row tid) := rfl
  rw [raw_eq ht] at he
  obtain ⟨z,run,hz⟩ := Roots.run (R := R) (M := M) (N := N) hc hw (held h live)
    (is := (gadget_kernel.body.drop 217).take 8) (fun j hj => by
      rw [List.getElem_take,List.getElem_drop]
      exact List.getElem?_eq_getElem _) (Roots.exec_append he)
  have hz' : Abs z 225 (prepared out row tid ++ (inputs out row tid ++ ρ)) := hz
  exact ⟨z,run,unheld hz' live⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Read
