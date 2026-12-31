import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttBuffers

/-!
# Global reads, including the high Shoup words and the two scale pointers
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Transform

/-- The words used by all threads of a block. No constraint separates
the input row from the output row of the same block. -/
structure Input {rows count : ℕ} (packed : ℕ) (heap : List Alloc) (f : Bool)
    (c : Group rows count) (b : Ports) {p : ℕ} (tab : Table p) (x : ℕ → ZMod p) : Prop where
  admit : (launch rows count packed heap).Admits (kernel f)
  limbs : count ≤ 16
  fields : Fields f packed (limb c) p b
  placed : Placed heap rows b f
  roots : Roots b f tab (machine rows count packed heap f).init
  values : rowWords b.src (poly c) (machine rows count packed heap f).init x

/-- Read-only even when a matrix is transformed in place. -/
def fixedInputs (b : Ports) (f : Bool) (l : Loc) := Sum.argsOnly l ∨ factors b f l

def addr (b : Buffer) (i : ℕ) := u b.addr + wide (u i) (u 8)

variable {p i n : ℕ} {heap : List Alloc} {b : Ports} {f : Bool} {tab : Table p}
  {rows count packed : ℕ} {c : Group rows count} {x : ℕ → ZMod p}

theorem addr_eq (v : Buffer) (hi : i < 1024) :
    addr v i = addPtr v.addr (8*i) := by
  rw [addr,stride (by omega) (by decide),addPtr]

theorem high_addr (v : Buffer) (hi : i < 1024) :
    off (addr v i) 4 = addPtr v.addr (4*(2*i+1)) := by
  rw [addr_eq v hi,off_eq,addPtr,addPtr,show 4*(2*i+1) = 8*i+4 by omega,
    u,UInt64.ofNat_add,UInt64.add_assoc]

theorem low_half {v : Buffer} {l : Loc} (h : v.field 4 (2*i) l) : v.field 8 i l := by
  obtain ⟨j,hj,rfl⟩ := h
  exact ⟨j,by omega,congrArg _ (by omega : v.offset+4*(2*i)+j = v.offset+8*i+j)⟩

theorem high_half {v : Buffer} {l : Loc} (h : v.field 4 (2*i+1) l) : v.field 8 i l := by
  obtain ⟨j,hj,rfl⟩ := h
  exact ⟨4+j,by omega,congrArg _ (by omega : v.offset+4*(2*i+1)+j = v.offset+8*i+(4+j))⟩

theorem word32 {v : ℕ} (hv : v < 2^32) : (u v).toNat = v :=
  toNat_ofNat_lt (by omega)

theorem Input.range (h : Input packed heap f c b tab x) : limb c < 16 :=
  (limb_lt c).trans_le h.limbs

theorem Input.power (h : Input packed heap f c b tab x) (t : Id rows count)
    (hi : i < 1024) :
    let P := machine rows count packed heap f
    Load (P.env t) (fixedInputs b f) P.init (.sp .global) 8
      (addr b.powers i).toNat (u (tab.entry f i)).toNat := by
  dsimp only
  have e := (tab.entry_lt f hi).trans (tab.small.trans (by decide : 2^31 < 2^32))
  rw [addr_eq _ hi, word32 e]
  exact load h.placed.powers h.admit (.inr rfl) (by omega) t
    (fun _ h => .inr (.inl ⟨i,hi,.inl h⟩)) (h.roots.powers i hi)

theorem Input.low (h : Input packed heap f c b tab x) (t : Id rows count)
    (hi : i < 1024) :
    let P := machine rows count packed heap f
    Load (P.env t) (fixedInputs b f) P.init (.sp .global) 4
      (addr b.powers i).toNat (u (tab.entry f i)).toNat := by
  dsimp only
  have e := (tab.entry_lt f hi).trans (tab.small.trans (by decide : 2^31 < 2^32))
  have low := (h.roots.powers i hi).low
  rw [Nat.mod_eq_of_lt e] at low
  rw [addr_eq _ hi, word32 e,show 8*i = 4*(2*i) by omega]
  exact load h.placed.powers h.admit (.inl rfl) (by omega) t
    (fun _ h => .inr (.inl ⟨i,hi,.inl (low_half h)⟩)) low

private theorem high_eq {v : ℕ} (h : v < 2^64) : (u (shoupWord v)).toNat = v / 2^32 := by
  rw [word32 (shoupWord_lt v),shoupWord,Nat.mod_eq_of_lt (by omega)]

theorem Input.high (h : Input packed heap f c b tab x) (t : Id rows count)
    (hi : i < 1024) :
    let P := machine rows count packed heap f
    Load (P.env t) (fixedInputs b f) P.init (.sp .global) 4
      (off (addr b.shoup i) 4).toNat (u (shoupWord (shoup64 (tab.entry f i) p))).toNat := by
  dsimp only
  have e := h.roots.shoup i hi
  rw [high_addr _ hi,high_eq e.1]
  exact load h.placed.shoup h.admit (.inl rfl) (by omega) t
    (fun _ h => .inr (.inl ⟨i,hi,.inr (high_half h)⟩)) e.high

theorem Input.scale (h : Input packed heap false c b tab x) (t : Id rows count) :
    let P := machine rows count packed heap false
    Load (P.env t) (fixedInputs b false) P.init (.sp .global) 4
      (u b.inv.addr).toNat (u tab.scale).toNat ∧
    Load (P.env t) (fixedInputs b false) P.init (.sp .global) 4
      (off (u b.invShoup.addr) 4).toNat (u (shoupWord (shoup64 tab.scale p))).toNat := by
  dsimp only
  have hl := (h.roots.inv rfl).low
  have he := tab.scale_lt.trans (tab.small.trans (by decide : 2^31 < 2^32))
  have hh := h.roots.invShoup rfl
  rw [Nat.mod_eq_of_lt he] at hl
  rw [word32 he,high_eq hh.1]
  constructor
  · have v := load (R := fixedInputs b false) (h.placed.inv rfl) h.admit (.inl rfl)
      (by decide : 4*(2*0)+4 ≤ 8) t (fun _ h => .inr (.inr ⟨rfl,.inl (low_half h)⟩)) hl
    rwa [addPtr,show u (4*(2*0)) = 0 by rfl,UInt64.add_zero] at v
  · have v := load (R := fixedInputs b false) (h.placed.invShoup rfl) h.admit (.inl rfl)
      (by decide : 4*(2*0+1)+4 ≤ 8) t (fun _ h => .inr (.inr ⟨rfl,.inr (high_half h)⟩)) hh.high
    rw [off_eq]
    exact v

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
