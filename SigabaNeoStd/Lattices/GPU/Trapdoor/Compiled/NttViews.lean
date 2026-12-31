import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttPhases

/-!
# Loads from a by-value view and generic accesses to its row of matrix coefficients
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Transform

variable {p i rows count packed : ℕ} {heap : List Alloc} {b : Ports}
  {f : Bool} {tab : Table p} {c : Group rows count} {x : ℕ → ZMod p}

structure ViewLoads (e : Env Reg Loc) (R : WriteSet) (M : Mem)
    (v : Buffer) (base : UInt64) (delta : ℕ) : Prop where
  rowStep : Load e R M (.sp .param) 8 (base - u (delta-8)).toNat 4096
  pointer : Load e R M (.sp .param) 8 (base - u delta).toNat (u v.addr).toNat
  colStep : Load e R M (.sp .param) 8 (base - u (delta-16)).toNat 4096
  stride : Load e R M (.sp .param) 8 (base - u (delta-24)).toNat 4
  width : Load e R M (.sp .param) 4 (base - u (delta-32)).toNat 4

private theorem viewLoads {R : WriteSet} (ro : ∀ n j, R (.byte n none j))
    (t : Id rows count) (f : Bool) {v : Buffer} {z base delta : ℕ}
    (hz : z < 16) (hd : (delta = 808 ∧ base = 48*z) ∨ (delta = 40 ∧ base = 768+48*z))
    (hv : ViewFields packed base v) :
    let P := machine rows count packed heap f
    ViewLoads (P.env t) R P.init v (viewBase z) delta := by
  have sub (k : ℕ) (hk : k ≤ 32) :
      (viewBase z - u (delta-k)).toNat = 262144+(base+k) := by
    rw [viewBase,u,← UInt64.ofNat_sub (by omega)]
    change (u _).toNat = _
    rw [toNat_ofNat_lt (by omega)]
    omega
  dsimp only
  constructor
  · rw [sub 8 (by decide)]
    exact packed_load ro f t (.inr rfl) (by omega) (by omega) hv.rowStep
  · rw [show (viewBase z - u delta).toNat = 262144+base from sub 0 (by decide),
      toNat_ofNat_lt (field_lt hv.pointer (by decide))]
    exact packed_load ro f t (.inr rfl) (by omega) (by omega) hv.pointer
  · rw [sub 16 (by decide)]
    exact packed_load ro f t (.inr rfl) (by omega) (by omega) hv.colStep
  · rw [sub 24 (by decide)]
    exact packed_load ro f t (.inr rfl) (by omega) (by omega) hv.stride
  · rw [sub 32 (by decide)]
    exact packed_load ro f t (.inl rfl) (by omega) (by omega) hv.width

theorem Input.src (h : Input packed heap f c b tab x) (t : Id rows count) :
    let P := machine rows count packed heap f
    ViewLoads (P.env t) (source b f (poly c)) P.init b.src (viewBase (limb c)) 808 :=
  viewLoads (fun _ _ => .inl trivial) t f h.range (.inl ⟨rfl,rfl⟩) h.fields.src

theorem Input.dst (h : Input packed heap f c b tab x) (t : Id rows count) :
    let P := machine rows count packed heap f
    ViewLoads (P.env t) (fixedInputs b f) P.init b.dst (viewBase (limb c)) 40 :=
  viewLoads (fun _ _ => .inl trivial) t f h.range (.inr ⟨rfl,rfl⟩) h.fields.dst

def cellPtr (v : Buffer) (y : ℕ) (i : UInt64) := u 4096 * u y + u v.addr + u 4096 * 0 + u 4 * i

def cellAddr (v : Buffer) (y i : ℕ) := cellPtr v y (u i)

theorem cellAddr_eq (v : Buffer) (y i : ℕ) :
    cellAddr v y i = addPtr v.addr (4*(y*1024+i)) := by
  rw [cellAddr, cellPtr, UInt64.mul_zero, UInt64.add_zero, UInt64.add_comm (u 4096 * u y),
    UInt64.add_assoc, addPtr,show 4*(y*1024+i) = 4096*y+4*i by omega]
  simp only [u, UInt64.ofNat_mul, UInt64.ofNat_add]

theorem Input.readCell (h : Input packed heap f c b tab x) (t : Id rows count)
    (hi : i < 1024) :
    let P := machine rows count packed heap f
    Load (P.env t) (source b f (poly c)) P.init .generic 4
      (cellAddr b.src (poly c) i).toNat (value x i).toNat := by
  dsimp only
  have hv := h.values i hi
  have hy := poly_lt c
  rw [cellAddr_eq, value, word32 hv.1]
  exact genericLoad h.placed.src h.admit h.placed.srcBase (by omega) t
    (fun _ l => .inr (.inr ⟨i,hi,l⟩)) hv

theorem Input.storeCell (h : Input packed heap f c b tab x) (t : Id rows count)
    {N : Mem} {y : ℕ → ZMod p} (out : rowWords b.dst (poly c) N y) (hi : i < 1024) :
    let P := machine rows count packed heap f
    Store (P.env t) N .generic 4 (cellAddr b.dst (poly c) i).toNat
      (value y i).toNat (b.dst.field 4 (poly c*1024+i)) := by
  dsimp only
  have hv := out i hi
  have hy := poly_lt c
  rw [cellAddr_eq, value, word32 hv.1]
  exact genericStore h.placed.dst h.admit h.placed.dstBase (by omega) t hv

theorem Input.scaleRead (h : Input packed heap false c b tab x) (t : Id rows count) :
    let P := machine rows count packed heap false
    Load (P.env t) (fixedInputs b false) P.init (.sp .param) 8
      (off (tablesBase (limb c)) 256).toNat (u b.inv.addr).toNat ∧
    Load (P.env t) (fixedInputs b false) P.init (.sp .param) 8
      (off (tablesBase (limb c)) 384).toNat (u b.invShoup.addr).toNat := by
  dsimp only
  have hz := h.range
  have step (k : ℕ) (hk : k ≤ 384) :
      (off (tablesBase (limb c)) k).toNat = 262144+(8*limb c+(1536+k)) := by
    rw [tablesBase,off_eq,u,← UInt64.ofNat_add]
    change (u _).toNat = _
    rw [toNat_ofNat_lt (by omega)]
    omega
  have ro : ∀ n j, fixedInputs b false (.byte n none j) := fun _ _ => .inl trivial
  constructor
  · rw [step 256 (by decide),toNat_ofNat_lt (field_lt (h.fields.inv rfl) (by decide))]
    exact packed_load ro false t (.inr rfl) (by omega) (by omega) (h.fields.inv rfl)
  · rw [step 384 (by decide),toNat_ofNat_lt (field_lt (h.fields.invShoup rfl) (by decide))]
    exact packed_load ro false t (.inr rfl) (by omega) (by omega) (h.fields.invShoup rfl)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
