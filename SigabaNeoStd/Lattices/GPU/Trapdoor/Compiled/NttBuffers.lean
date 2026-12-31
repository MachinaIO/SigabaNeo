import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttEntry
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttGlobal
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SharedLaunch

/-!
# One limb of the by-value RawNttBatch argument and its data buffers
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Transform

/-- Addresses of one source and one destination view and the roots used
by this block. Source and destination may refer to the same memory. -/
structure Ports where
  src : Buffer
  dst : Buffer
  powers : Buffer
  shoup : Buffer
  inv : Buffer
  invShoup : Buffer

/-- Fields read by a transform of contiguous polynomials with one column.
The descriptor occupies 48 bytes. -/
structure ViewFields (packed base : ℕ) (v : Buffer) : Prop where
  pointer : bits packed (8*base) 64 = v.addr
  rowStep : bits packed (8*(base+8)) 64 = 4096
  colStep : bits packed (8*(base+16)) 64 = 4096
  stride : bits packed (8*(base+24)) 64 = 4
  width : bits packed (8*(base+32)) 32 = 4

/-- The two arrays of sixteen views precede four arrays of pointers.
An auxiliary-only forward transform can use the second prime in slot zero.
The scale pointers are absent on that path. -/
structure Fields (f : Bool) (packed z p : ℕ) (b : Ports) : Prop where
  src : ViewFields packed (48*z) b.src
  dst : ViewFields packed (768+48*z) b.dst
  modulus : bits packed (8*(48*z+808)) 32 = p
  powers : bits packed (8*(8*z+1536)) 64 = b.powers.addr
  shoup : bits packed (8*(8*z+1664)) 64 = b.shoup.addr
  inv : f = false → bits packed (8*(8*z+1792)) 64 = b.inv.addr
  invShoup : f = false → bits packed (8*(8*z+1920)) 64 = b.invShoup.addr

def rowBytes (b : Buffer) (y : ℕ) (l : Loc) :=
  ∃ i < 1024, b.field 4 (y*1024+i) l

def factors (b : Ports) (f : Bool) (l : Loc) :=
  (∃ i < 1024, b.powers.field 8 i l ∨ b.shoup.field 8 i l) ∨
  (f = false ∧ (b.inv.field 8 0 l ∨ b.invShoup.field 8 0 l))

def source (b : Ports) (f : Bool) (y : ℕ) (l : Loc) :=
  Sum.argsOnly l ∨ factors b f l ∨ rowBytes b.src y l

def rowWords (b : Buffer) (y : ℕ) (M : Mem) {p : ℕ} (x : ℕ → ZMod p) :=
  ∀ i < 1024, b.initialized M 4 (y*1024+i) (x i).val

structure Placed (heap : List Alloc) (rows : ℕ) (b : Ports) (f : Bool) : Prop where
  src : b.src.Fits heap (4096*rows)
  dst : b.dst.Fits heap (4096*rows)
  srcBase : ptxHeapBase ≤ b.src.addr
  dstBase : ptxHeapBase ≤ b.dst.addr
  powers : b.powers.Fits heap 8192
  shoup : b.shoup.Fits heap 8192
  inv : f = false → b.inv.Fits heap 8
  invShoup : f = false → b.invShoup.Fits heap 8

structure Roots {p : ℕ} (b : Ports) (f : Bool) (tab : Table p) (M : Mem) : Prop where
  powers : ∀ i < 1024, b.powers.initialized M 8 i (tab.entry f i)
  shoup : ∀ i < 1024, b.shoup.initialized M 8 i (shoup64 (tab.entry f i) p)
  inv : f = false → b.inv.initialized M 8 0 tab.scale
  invShoup : f = false → b.invShoup.initialized M 8 0 (shoup64 tab.scale p)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
