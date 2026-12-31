import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixLoads

/-!
# Instructions 1274 to 1292 of raw_matrix_mul_kernel: the store before the barrier

Every thread arrives at instruction 1274 with the residue of its term in register 60.
It reads the word count and the row count from the parameter block, tests its word
and row against them, and stores the residue in the shared array at
`1024+512*i+8*lane`, where `i` is its term and `lane` its lane. The block then meets
at the barrier of instruction 1287.

| lines | instructions |
| --- | --- |
| 1274..1275 | the word count (argument 8) and the row count (argument 7) |
| 1276..1278 | register 962: the word and the row are in range |
| 1279..1285 | the address of the shared cell |
| 1286 | the store of register 60 |
| 1287 | the barrier, which this file does not cross |
| 1288..1291 | threads of a term other than 0 leave through instruction 1369 |

The launch passes 1024 as argument 8, at parameter address 2359296, and `rows` as
argument 7, at parameter address 2097152.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R W : WriteSet} {M N : Mem}
  {s : Thread} {C : List PInstr} {pc : ℕ} {ρ : SymRegs}

/-! ## Generic rules -/

/-- One scalar load from an immediate address. -/
theorem ldImm {sp : Win} {w d a : ℕ} {v : UInt64} (h : Abs s pc ρ)
    (hc : (P.env t).code = C) (hi : C[pc]? = some (none,.ld .weak sp w [d] (.imm a)))
    (hl : Load (P.env t) R M sp w a v.toNat) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((d,v)::ρ) :=
  ⟨_,Lane.load h.1 (by rw [hc,h.2.1,hi]) rfl hl,h.set d v⟩

/-- One scalar store of a register through a 32-bit address register. -/
theorem stReg {sp : Win} {w r b : ℕ} {y v : UInt64} (h : Abs s pc ρ)
    (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (hi : C[pc]? = some (none,.st .weak sp w (.disp r 32 (Int.ofNat 0)) [.reg b]))
    (hr : look ρ r = some y) (hb : look ρ b = some v)
    (hs : Store (P.env t) N sp w (low32 (off y 0)).toNat v.toNat W) :
    ∃ z, Lane P t R M N s z W ∧ Abs z (pc+1) ρ := by
  have hx : src ρ (.disp r 32 (Int.ofNat 0)) = some (low32 (off y 0)) := by
    change (look ρ r).map (fun x => low32 (off x 0)) = _
    rw [hr]
    rfl
  have hv : src ρ (.reg b) = some v := hb
  have now : (P.env t).code[s.pc]? =
      some (none,.st .weak sp w (.disp r 32 (Int.ofNat 0)) [.reg b]) := by
    rw [hc,h.2.1,hi]
  exact ⟨_,Lane.store h.1 now (src_ok h hw hx) (src_ok h hw hv) hs,
    h.1,congrArg (·+1) h.2.1,h.2.2⟩

/-- A thread at an `exit` instruction ends without a fault. -/
theorem leaves (h : Abs s pc ρ) (hc : (P.env t).code = C) (he : C[pc]? = some (none,.exit)) :
    ∃ z, Lane P t R M N s z blank ∧ z.pc = (P.env t).code.length ∧ z.fault = false :=
  ⟨_,Lane.exit h.1 (by rw [hc,h.2.1,he]),rfl,h.1⟩

/-! ## Values -/

private theorem shifted {a n : ℕ} (h : a*2^n < 2^32) (hn : n < 32) :
    shl32 (u a) (u n) = u (2^n*a) := by
  have ha : a < 2^64 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right a (Nat.two_pow_pos n)) (h.trans (by decide))
  have small : n.min 32 = n := Nat.min_eq_left hn.le
  unfold shl32
  rw [toNat_ofNat_lt ha,toNat_ofNat_lt (hn.trans (by decide)),
    Nat.mod_eq_of_lt (hn.trans (by decide)),small,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt h,Nat.mul_comm]

/-- The address of the shared cell of term `i` and lane `lane`. -/
def cellAt (i lane : ℕ) : ℕ := 1024+512*i+8*lane

private theorem address {i lane : ℕ} (hi : i < 4) (hl : lane < 64) :
    low32 (low32 (1024 + shl32 (u i) (u 9)) + shl32 (u lane) (u 3)) = u (cellAt i lane) := by
  rw [shifted (by omega) (by decide),shifted (by omega) (by decide),
    show (1024 : UInt64) = u 1024 from rfl,← UInt64.ofNat_add,low32_ofNat (by omega),
    ← UInt64.ofNat_add,low32_ofNat (by omega)]
  rfl

private theorem target {a : ℕ} (h : a < 2^32) : (low32 (off (u a) 0)).toNat = a := by
  rw [off_eq,show u a + UInt64.ofNat 0 = u a from UInt64.add_zero _,low32_ofNat h,
    toNat_ofNat_lt (h.trans (by decide))]

/-! ## The store before the barrier -/

/-- The registers of a thread at instruction 1274: the residue `x` of its term, the
prime, and its coordinates. -/
def barIn (x p limb lane i k row col : ℕ) : SymRegs :=
  [(60,u x),(41,u p),(0,u limb),(3,u lane),(5,u i),(23,u k),(30,u row),(35,u col)]

/-- The registers that are live at the barrier and after it. -/
def barOut (x p limb lane i k row col : ℕ) : SymRegs :=
  [(962,1),(964,u i),(966,1024),(968,u (8*lane)),
    (60,u x),(41,u p),(0,u limb),(23,u k),(30,u row),(35,u col)]

/-- The registers of the leading term at instruction 1292. -/
def barLead (x p limb lane k row col : ℕ) : SymRegs :=
  [(966,1024),(968,u (8*lane)),(60,u x),(41,u p),(0,u limb),(23,u k),(30,u row),(35,u col)]

set_option hygiene false in
local macro "live" : tactic => `(tactic| repeat first | exact trivial | refine ⟨rfl,?_⟩)

/-- Lines 1274 to 1286: the thread stores its residue in its shared cell and stands at
the barrier. The only write is that cell. -/
theorem publish {x p limb lane i k row col words rows : ℕ}
    (hc : (P.env t).code = raw_matrix_mul_kernel.body) (hw : (P.env t).window = 0)
    (hi : i < 4) (hl : lane < 64) (hrow : row < rows) (hk : k < words) (hx : x < 2^64)
    (hwords : Load (P.env t) R M (.sp .param) 8 2359296 words)
    (hrows : Load (P.env t) R M (.sp .param) 8 2097152 rows)
    (cell : Store (P.env t) N (.sp .shared) 8 (cellAt i lane) x W)
    (h : Abs s 1274 (barIn x p limb lane i k row col)) :
    ∃ z, Lane P t R M N s z W ∧ Abs z 1287 (barOut x p limb lane i k row col) := by
  have bw : words < 2^64 := hwords.choose_spec.2.2.2.1
  have br : rows < 2^64 := hrows.choose_spec.2.2.2.1
  have flag : (((if (u k).toNat < (u words).toNat then (1 : UInt64) else 0) &&&
      if (u row).toNat < (u rows).toNat then 1 else 0) &&& 1) = 1 := by
    rw [toNat_ofNat_lt (hk.trans bw),toNat_ofNat_lt bw,toNat_ofNat_lt (hrow.trans br),
      toNat_ofNat_lt br,ite_eq_left hk,ite_eq_left hrow]
    rfl
  have ha : cellAt i lane < 2^32 := by unfold cellAt; omega
  rw [← toNat_ofNat_lt bw] at hwords
  rw [← toNat_ofNat_lt br] at hrows
  rw [← toNat_ofNat_lt hx,← target ha] at cell
  obtain ⟨a₁,l₁,h₁⟩ := ldImm (N := N) h hc rfl hwords
  obtain ⟨a₂,l₂,h₂⟩ := ldImm (N := N) h₁ hc rfl hrows
  rw [← List.append_nil ((959,u rows)::_)] at h₂
  obtain ⟨a₃,l₃,h₃⟩ := steps (R := R) (M := M) (N := N) h₂ hc hw 6 _ rfl rfl
  obtain ⟨a₄,l₄,h₄⟩ := opStep (R := R) (M := M) (N := N) h₃ hc hw (o := .mov) rfl [1024]
    rfl rfl rfl 1024 rfl
  obtain ⟨a₅,l₅,h₅⟩ := steps (R := R) (M := M) (N := N) h₄ hc hw 3 _ rfl rfl
  have h₆ : Abs a₅ 1286 [(969,u (cellAt i lane)),(968,u (8*lane)),(966,1024),(964,u i),
      (962,1),(60,u x),(41,u p),(0,u limb),(23,u k),(30,u row),(35,u col)] := by
    rw [← address hi hl,
      ← (show shl32 (u lane) (u 3) = u (8*lane) from shifted (by omega) (by decide)),← flag]
    exact h₅.sub (Live.sub (by live))
  obtain ⟨z,lz,hz⟩ := stReg (R := R) (M := M) h₆ hc hw rfl rfl rfl cell
  exact ⟨z,l₁.before <| l₂.before <| l₃.before <| l₄.before <| l₅.before lz,
    hz.sub (Live.sub (by live))⟩

/-! ## After the barrier -/

/-- Lines 1288 to 1291 for the leading term: the thread goes on to the reduction of
the four shared cells of its lane. -/
theorem lead {x p limb lane k row col : ℕ}
    (hc : (P.env t).code = raw_matrix_mul_kernel.body) (hw : (P.env t).window = 0)
    (h : Abs s 1288 (barOut x p limb lane 0 k row col)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 1292 (barLead x p limb lane k row col) := by
  rw [← List.append_nil (barOut _ _ _ _ _ _ _ _)] at h
  obtain ⟨a,la,ha⟩ := steps (R := R) (M := M) (N := N) h hc hw 3 _ rfl rfl
  obtain ⟨z,lz,hz⟩ := fall (R := R) (M := M) (N := N) ha hc (dest := 1369) rfl rfl
  exact ⟨z,la.before lz,hz.sub (Live.sub (by live))⟩

/-- Lines 1288 to 1291 and 1369 for every other term: the thread ends. -/
theorem follow {x p limb lane i k row col : ℕ}
    (hc : (P.env t).code = raw_matrix_mul_kernel.body) (hw : (P.env t).window = 0)
    (hi : i < 4) (h0 : i ≠ 0)
    (h : Abs s 1288 (barOut x p limb lane i k row col)) :
    ∃ z, Lane P t R M N s z blank ∧ z.pc = (P.env t).code.length ∧ z.fault = false := by
  rw [← List.append_nil (barOut _ _ _ _ _ _ _ _)] at h
  obtain ⟨a,la,ha⟩ := steps (R := R) (M := M) (N := N) h hc hw 3 _ rfl rfl
  obtain ⟨b,lb,hb⟩ := taken (R := R) (M := M) (N := N) ha hc (dest := 1369) rfl rfl (by
    have ne : ¬(u i).toNat % 2^32 = (UInt64.ofNat 0).toNat % 2^32 := by
      rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
      exact h0
    rw [ite_eq_right ne]
    decide)
  obtain ⟨z,lz,hz⟩ := leaves (R := R) (M := M) (N := N) hb hc rfl
  exact ⟨z,la.before (lb.before lz),hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
