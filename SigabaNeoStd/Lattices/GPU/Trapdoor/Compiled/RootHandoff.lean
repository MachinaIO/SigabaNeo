import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Handoff
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttPair
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootGrid

/-!
# Handing the generated root tables to the NTT launches

The roots launch writes four tables of 16400 bytes into the key. A later NTT
launch describes its own heap, so the same device bytes may be reached through
another allocation slot and another offset. The boundary is one `Buffer.Feeds`
per table: it equates the device address of the table with the address of the
view and carries the serialized bytes from the memory left by the roots launch
to the initial memory of the NTT launch. No value of a twiddle factor is
assumed here. All of them come from `Roots.tables`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Transform

namespace Roots

/-- The postcondition of `Roots.tables`: every table placed in the key holds
the roots of its prime and direction. -/
def Tables (key : Buffer) (m : Mem) : Prop :=
  ∀ a f b, placed key a f b → Ntt.Roots b f (selected a) m

/-- The first byte of the table of a prime and a direction inside the key.
The order is main forward, main inverse, auxiliary forward, auxiliary inverse. -/
def origin (key : Buffer) (a f : Bool) : Buffer :=
  key.shift (16400*(2*a.toNat + (!f).toNat))

/-- The pointers of a launch into one view of a table. The powers occupy the
first 8192 bytes and their quotients the next 8192. The scale and its quotient
follow. They are read by the inverse transform only. -/
structure Views (view : Buffer) (f : Bool) (b : Ntt.Ports) : Prop where
  powers : b.powers = view
  shoup : b.shoup = view.shift 8192
  inv : f = false → b.inv = view.shift 16384
  invShoup : f = false → b.invShoup = view.shift 16392

variable {key view : Buffer} {M N : Mem} {a f : Bool} {b : Ntt.Ports}

theorem origin_addr (key : Buffer) (a f : Bool) :
    (origin key a f).addr = key.addr + 16400*(2*a.toNat + (!f).toNat) := rfl

/-- A word behind the origin of a fed table is read through the view at the
same distance, whatever the slots and offsets of the two launches are. -/
private theorem carry {n m k c i v : ℕ} (h : (key.shift n).Feeds M view N 8 c 0 0)
    (e : m = 8*k) (hk : k+i < c) (read : (key.shift (n+m)).initialized M 8 i v) :
    (view.shift m).initialized N 8 i v := by
  subst e
  refine ⟨read.1,fun j hj => ?_⟩
  have d : N (.heap view.slot (view.offset + 8*(0+(k+i)) + j)) =
      M (.heap key.slot (key.offset + n + 8*(0+(k+i)) + j)) := h.data (k+i) hk j hj
  have r : M (.heap key.slot (key.offset + (n+8*k) + 8*i + j)) = _ := read.2 j hj
  change N (.heap view.slot (view.offset + 8*k + 8*i + j)) = _
  rw [show view.offset + 8*k + 8*i + j = view.offset + 8*(0+(k+i)) + j by omega,d,← r,
    show key.offset + n + 8*(0+(k+i)) + j = key.offset + (n+8*k) + 8*i + j by omega]

/-- The roots read by a launch whose view of a table continues the bytes left
by the roots launch. The forward transform needs the first `2048` words. The
inverse transform needs all `2050`. -/
theorem Tables.feed {c : ℕ} (h : Tables key M)
    (feeds : (origin key a f).Feeds M view N 8 c 0 0) (v : Views view f b)
    (two : 2048 ≤ c) (all : f = false → 2050 ≤ c) :
    Ntt.Roots b f (selected a) N := by
  have r := h a f ⟨b.src,b.dst,_,_,_,_⟩ ⟨rfl,rfl,rfl,rfl⟩
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun e => ?_,fun e => ?_⟩
  · rw [v.powers]
    exact carry (m := 0) (k := 0) feeds rfl (by omega) (r.powers i hi)
  · rw [v.shoup]
    exact carry (k := 1024) feeds rfl (by omega) (r.shoup i hi)
  · rw [v.inv e]
    exact carry (k := 2048) feeds rfl (by have := all e; omega) (r.inv e)
  · rw [v.invShoup e]
    exact carry (k := 2049) feeds rfl (by have := all e; omega) (r.invShoup e)

/-- One `Feeds` of the whole 16400-byte table serves both directions. -/
theorem Tables.roots (h : Tables key M)
    (feeds : (origin key a f).Feeds M view N 8 2050 0 0) (v : Views view f b) :
    Ntt.Roots b f (selected a) N :=
  h.feed feeds v (by decide) (fun _ => Nat.le_refl _)

/-- The device address of every pointer is the address chosen by the roots
launch. The equation does not mention the allocation of either launch. -/
theorem Views.addresses {c : ℕ} (v : Views view f b)
    (feeds : (origin key a f).Feeds M view N 8 c 0 0) :
    b.powers.addr = (origin key a f).addr ∧
    b.shoup.addr = (origin key a f).addr + 8192 ∧
    (f = false → b.inv.addr = (origin key a f).addr + 16384) ∧
    (f = false → b.invShoup.addr = (origin key a f).addr + 16392) := by
  have e : (origin key a f).addr = view.addr := by
    have := feeds.address
    omega
  rw [e]
  refine ⟨by rw [v.powers],by rw [v.shoup]; rfl,fun i => by rw [v.inv i]; rfl,
    fun i => by rw [v.invShoup i]; rfl⟩

end Roots

namespace Ntt

namespace Batch

variable {n p : ℕ} {b : Batch n} {f a : Bool} {key view : Buffer} {M : Mem}

/-- A one-limb launch is ready once its view of the table of either prime
continues the bytes of the roots launch. The auxiliary prime uses limb zero
here as well. -/
theorem Layout.ready (l : b.Layout f (Roots.modulus a)) (h : Roots.Tables key M)
    (feeds : (Roots.origin key a f).Feeds M view (b.start f) 8 2050 0 0)
    (v : Roots.Views view f b.ports) :
    b.Ready f (Roots.selected a) :=
  ⟨l,h.roots feeds v⟩

/-- The packed argument carries the device addresses of the generated table. -/
theorem Layout.pointers {c : ℕ} {N : Mem} (l : b.Layout f p)
    (feeds : (Roots.origin key a f).Feeds M view N 8 c 0 0)
    (v : Roots.Views view f b.ports) :
    bits b.packed (8*1536) 64 = (Roots.origin key a f).addr ∧
    bits b.packed (8*1664) 64 = (Roots.origin key a f).addr + 8192 ∧
    (f = false → bits b.packed (8*1792) 64 = (Roots.origin key a f).addr + 16384) ∧
    (f = false → bits b.packed (8*1920) 64 = (Roots.origin key a f).addr + 16392) := by
  obtain ⟨x,y,z,w⟩ := v.addresses feeds
  exact ⟨l.fields.powers.trans x,l.fields.shoup.trans y,
    fun e => (l.fields.inv e).trans (z e),fun e => (l.fields.invShoup e).trans (w e)⟩

end Batch

namespace Pair

variable {n : ℕ} {b : Pair n} {f : Bool} {key lo hi : Buffer} {M : Mem}

/-- A two-limb launch is ready once its views of the main and the auxiliary
table continue the bytes of the roots launch. -/
theorem Layout.ready (l : b.Layout f) (h : Roots.Tables key M)
    (loFeeds : (Roots.origin key false f).Feeds M lo (b.start f) 8 2050 0 0)
    (hiFeeds : (Roots.origin key true f).Feeds M hi (b.start f) 8 2050 0 0)
    (loViews : Roots.Views lo f b.lo) (hiViews : Roots.Views hi f b.hi) :
    b.Ready f :=
  ⟨l,h.roots (a := false) loFeeds loViews,h.roots (a := true) hiFeeds hiViews⟩

end Pair

end Ntt

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
