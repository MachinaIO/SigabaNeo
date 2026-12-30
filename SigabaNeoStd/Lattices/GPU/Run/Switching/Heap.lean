import SigabaNeoStd.Lattices.GPU.Run.WordIO
import SigabaNeoStd.Lattices.GPU.Run.Switching.Device
import SigabaNeoStd.Lattices.GPU.Run.Switching.Bounds
import SigabaNeoStd.Lattices.GPU.Run.Switching.Cells

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! The same little-endian representation is used for inputs, table
constants, temporary data, and final readback. All bounds are in words. -/

def record (M : Mem) (k : ℕ) (v : Values) : Mem
  | l@(.heap a j) => if k = a then .num (bits (v (j/8)).toNat (8*(j%8)) 8) else M l
  | l => M l

def hasWord (M : Mem) (k i : ℕ) (v : UInt64) :=
  ∀ j < 8, M (.heap k (8*i+j)) = .num (bits v.toNat (8*j) 8)

def piece (k i : ℕ) := bytes k (8*i) 8

def Stable {n : ℕ} (P : Machine (Threads n)) (M : Mem) :=
  ∀ l, ro 1 l → P.init l = M l

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}

variable {M N : Mem} {v : Values} {k n : ℕ} {R : Loc → Prop} {y : UInt64}

theorem recorded (M : Mem) (k i : ℕ) (v : Values) : hasWord (record M k v) k i (v i) := by
  intro j hj
  simp [record,show (8*i+j)/8 = i by omega,show (8*i+j)%8 = j by omega]

theorem hasWord.copy (h : hasWord M k i y) (f : ∀ l, piece k i l → M l = N l) :
    hasWord N k i y :=
  fun j hj => (f _ ⟨j,hj,rfl⟩).symm.trans (h _ hj)

theorem Stable.record (h : Stable P M) (hk : isWritableAllocIdx 1 k = true) :
    Stable P (Switching.record M k v) := by
  intro l hl
  rw [h _ hl]
  unfold Switching.record
  split
  · split
    · rename_i eq
      subst_vars
      exact (Bool.false_ne_true (hl.symm.trans hk)).elim
    · rfl
  · rfl

theorem Stable.install (h : Stable P M) (a : Tile) (c : ℕ) (v : Values) :
    Stable P (install "smem" a c v M) :=
  fun _ hl => (h _ hl).trans (unchanged _ _ (fun hs => hs.free hl))

namespace Device

theorem read (D : Device p P x L) (Mstable : Stable P M) (t : GridId p)
    (port : Fin m.inputs) (eq : x.views p port = ofWords n v) (hi : i < n)
    (allow : ∀ l, ro 1 l → R l) :
    Load (P.env t) R M .generic 8 (address (u (L.inAddrs port)) i).toNat (v i).toNat := by
  have len : (x.views p port).size = 8*n := by rw [eq,ofWords_size]
  obtain ⟨ha,hb⟩ := D.input port
  rw [len] at hb
  have atAddr : ptxHeapBase ≤ (address (u (L.inAddrs port)) i).toNat := by
    rw [address,← UInt64.ofNat_add,toNat_ofNat_lt (by omega)]
    omega
  apply (D.heap t).generic.load atAddr
  have h := (D.view t).read port 8 (8*i) (.inr rfl) (by omega) (by omega)
    (v i).toNat (v i).toNat_lt (fun j hj => by rw [eq];exact ofWords_byte v hi hj)
  exact h.transport allow Mstable

theorem table (D : Device p P x L) (Mstable : Stable P M) (t : GridId p)
    (hj : j < m.tables p.l) (hi : i < 49168) (allow : ∀ l, ro 1 l → R l) :
    Load (P.env t) R M .generic 8 (address (u (L.inAddrs m.tab)) (49168*j+i)).toNat
      (p.limb j i).toNat :=
  D.read Mstable t m.tab (v := p.table) rfl (p.table_lt hj hi) allow

theorem source (D : Device p P x L) (Mstable : Stable P M) (t : GridId p)
    (hi : i < p.srcLen) (allow : ∀ l, ro 1 l → R l) :
    Load (P.env t) R M .generic 8 (address (u (L.inAddrs m.src)) i).toNat (x.src i).toNat :=
  D.read Mstable t m.src (v := x.src) rfl hi allow

theorem readScratch (D : Device p P x L) (t : GridId p) (hi : i < p.scratchLen)
    (value : hasWord M 3 i y) (allow : ∀ l, piece 3 i l → R l) :
    Load (P.env t) R M (.sp .global) 8 (address (u L.scratchAddr) i).toNat y.toNat :=
  Load.of_map ((D.heap t).scratch i (by unfold Dimensions.scratch;omega))
    (fun j hj => allow _ ⟨j,hj,rfl⟩) y.toNat_lt value

theorem storeScratch (D : Device p P x L) (t : GridId p) (hi : i < p.scratchLen)
    (value : hasWord M 3 i y) :
    Store (P.env t) M (.sp .global) 8 (address (u L.scratchAddr) i).toNat y.toNat (piece 3 i) := by
  apply Store.of_map ((D.heap t).scratch i (by unfold Dimensions.scratch;omega))
  · intro a b h;simpa using h
  · exact fun _ => Iff.rfl
  · rw [Nat.mod_eq_of_lt y.toNat_lt]
    exact value

theorem outCells (D : Device p P x L) (t : GridId p) (hi : i < p.outLen) :
    (P.env t).elems .generic 8 1 (address (u (L.outAddrs 0)) i).toNat =
    some [(List.range 8).map fun j => Loc.heap 6 (8*i+j)] := by
  have ha : ptxHeapBase ≤ (address (u (L.outAddrs 0)) i).toNat := by
    obtain ⟨ha,hb⟩ := D.output
    rw [address,← UInt64.ofNat_add,toNat_ofNat_lt (by omega)]
    omega
  rw [(D.heap t).generic.elems ha]
  exact (D.view t).write 0 8 (8*i) (.inr rfl) (by omega) (by unfold Dimensions.sizes;omega)

theorem readOut (D : Device p P x L) (t : GridId p) (hi : i < p.outLen)
    (value : hasWord M 6 i y) (allow : ∀ l, piece 6 i l → R l) :
    Load (P.env t) R M .generic 8 (address (u (L.outAddrs 0)) i).toNat y.toNat :=
  Load.of_map (D.outCells t hi) (fun j hj => allow _ ⟨j,hj,rfl⟩) y.toNat_lt value

theorem storeOut (D : Device p P x L) (t : GridId p) (hi : i < p.outLen)
    (value : hasWord M 6 i y) :
    Store (P.env t) M .generic 8 (address (u (L.outAddrs 0)) i).toNat y.toNat (piece 6 i) := by
  apply Store.of_map (D.outCells t hi)
  · intro a b h;simpa using h
  · exact fun _ => Iff.rfl
  · rw [Nat.mod_eq_of_lt y.toNat_lt]
    exact value

end Device

end SigabaNeo.Lattices.GPU.Switching
