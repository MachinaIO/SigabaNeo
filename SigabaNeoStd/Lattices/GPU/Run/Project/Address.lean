import SigabaNeoStd.Lattices.GPU.Run.Project.Device

namespace SigabaNeo.Lattices.GPU.Project
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw
variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N M : Mem} {w j : ℕ}

variable {d : KDecoded}

/-! Reads from MxxRawMatrixLimb records and ModulusConversionMetadata.
Each metadata field occupies eight bytes even for a narrow device load. -/

def ptr (b : Bool) := if b then 524288 else 262144
def descPtr (b : Bool) (j : ℕ) := u (ptr b) + u j * 48
def address (w : ℕ) (L : Layout) (b : Bool) (t : Id p) (j : ℕ) :=
  u (w*p.matrix.cols*p.degree) * u (row t) + u (p.base w L b j) +
    u (w*p.degree) * u (col t) + u w * u (coeff t)

theorem address_eq (w : ℕ) (L : Layout) (b : Bool) (t : Id p) (j : ℕ) :
    address w L b t j =
      addPtr (if b then L.outAddrs 0 else L.inAddrs 0) (w*(j*p.count+idx t)) := by
  rw [address,Param.base,linear,Param.count,row,col,coeff,Nat.add_assoc,
    pair_eq,Nat.add_mul, Nat.add_assoc,pair_eq,Nat.mul_assoc]

theorem arg (D : Device p w d P L f) (t : Id p) (b : Bool) :
    Native.Argument (P.env t) P.init (ptr b) (8*384) (Native.words 384 (p.batch w L b)) :=
  by cases b;exact D.src t;exact D.dst t

theorem record_addr {a : ℕ} (b : Bool) (hj : j < 64) (ha : a < 6) :
    (off (descPtr b j) (8*a)).toNat = ptr b + 8*(6*j+a) := by
  have eq := at_desc (ptr b) 0 j a
  rw [Nat.zero_add,Nat.add_zero] at eq
  have hc : ptr b ≤ 524288 := by cases b <;> decide
  rw [descPtr,eq,toNat_ofNat_lt (by omega)]
  omega

theorem field_read (D : Device p w d P L f) (t : Id p) (b : Bool) (hj : j < p.num b)
    (a : ℕ) (ha : a < 4) :
    Load (P.env t) (Block.ro 1) P.init (.sp .param) 8 (off (descPtr b j) (8*a)).toNat
      (p.descriptor w L b j a).toNat := by
  have small := hj.trans_le (p.few b)
  have rd := (arg D t b).word (show 6*j+a < 384 by omega)
  rw [p.desc w L b hj (by omega)] at rd
  rw [record_addr b small (by omega)]
  exact rd

theorem width_read (D : Device p w d P L f) (t : Id p) (b : Bool) (hj : j < p.num b) :
    Load (P.env t) (Block.ro 1) P.init (.sp .param) 4 (off (descPtr b j) (8*4)).toNat
      (u w).toNat := by
  have small := hj.trans_le (p.few b)
  have rd := (arg D t b).dword (show 6*j+4 < 384 by omega)
  rw [p.desc w L b hj (by decide),Param.descriptor,field,width_field (by have := D.hw;omega)] at rd
  rw [record_addr b small (by decide)]
  exact rd

theorem input (D : Device p w d P L f) (ha : Active t) (hj : j < p.source) :
    Load (P.env t) (Block.ro 1) P.init .generic w (address w L false t j).toNat
      (truncate w (f (j*p.count+idx t))).toNat := by
  rw [address_eq]
  exact Raw.load (D.heap t) D.hw 0 (n := p.inputsN) rfl (pair_lt hj ha)

abbrev work (p : Param) (w : ℕ) (P : Machine (Id p)) (f : Data) :=
  contents p w f P.init
abbrev result (p : Param) (w : ℕ) (P : Machine (Id p)) (f : Data) :=
  results (work p w P f) 0 (fun _ : Fin 1 => p.output w f)

theorem trunc (hw : w = 4 ∨ w = 8) (f : Data) (t : Id p) (j : ℕ) :
    truncate w (p.value w f (idx t) j) = p.value w f (idx t) j := by
  rw [← UInt64.toNat_inj,truncate_val hw,Nat.mod_eq_of_lt (p.bound w f _ _ hw)]

theorem output (D : Device p w d P L f) (ha : Active t) (hj : j < p.target) :
    Store (P.env t) (result p w P f) .generic w (address w L true t j).toNat
      (p.value w f (idx t) (p.keep j)).toNat (cellBytes w t j) := by
  rw [address_eq]
  have h := Raw.store (f := p.project w f) (D.heap t) D.hw (n := p.outputsN) rfl (pair_lt hj ha)
  rw [p.get w f ha,trunc D.hw] at h
  obtain ⟨ls,e,len,nd,mem,val⟩ := h
  refine ⟨ls,e,len,nd,mem,?_⟩
  intro a l hl
  obtain ⟨b,hb,rfl⟩ := (mem l).mpr (List.mem_of_getElem? hl)
  exact val a _ hl

theorem metaRead (D : Device p w d P L f) (t : Id p) {k : ℕ} (hk : k = 4 ∨ k = 8)
    (hj : j < 16965) (hv : (p.metadata w j).toNat < 2^(8*k)) :
    Load (P.env t) (Block.ro 1) P.init (.sp .global) k
      (addPtr (L.inAddrs 1) (8*j)).toNat (p.metadata w j).toNat := by
  apply (D.heap t).read 1 _ _ hk (by rcases hk with rfl|rfl <;> omega) _ _ hv
  · intro a ha
    exact ofWords_byte _ hj (by omega)
  · change 8*j+k ≤ (ofWords 16965 _).size
    rw [ofWords_size]
    omega

theorem meta64 (D : Device p w d P L f) (t : Id p) (j : ℕ) (hj : j < 16965) :
    Load (P.env t) (Block.ro 1) P.init (.sp .global) 8
      (addPtr (L.inAddrs 1) (8*j)).toNat (p.metadata w j).toNat :=
  metaRead D t (.inr rfl) hj (p.metadata w j).toNat_lt

theorem meta_offset {n : ℕ} (L : Layout) (hj : j < 64) :
    off (u (L.inAddrs 1) + shl64 (u j) 3) (8*n) = addPtr (L.inAddrs 1) (8*(n+j)) := by
  rw [show shl64 (u j) 3 = u (8*j) from shl64_ofNat (by omega),off_eq,addPtr,← UInt64.ofNat_add,
    ← UInt64.ofNat_add,← UInt64.ofNat_add]
  congr 1
  ring

theorem read_q (D : Device p w d P L f) (t : Id p) (hj : j < p.source) :
    Load (P.env t) (Block.ro 1) P.init (.sp .global) w
      (off (u (L.inAddrs 1) + shl64 (u j) 3) (8*133)).toNat (p.q j).toNat := by
  have small := hj.trans_le p.src.2
  have eq := p.meta_q w hj
  have rd := metaRead D t D.hw (show 133+j < 16965 by omega) (by rw [eq];exact D.fits _ hj)
  rwa [meta_offset L small,← eq]

theorem read_r (D : Device p w d P L f) (t : Id p) (hj : j < p.source) :
    Load (P.env t) (Block.ro 1) P.init (.sp .global) w
      (off (u (L.inAddrs 1) + shl64 (u j) 3) (8*16837)).toNat
      (u (reciprocal (8*w) (p.q j).toNat)).toNat := by
  have small := hj.trans_le p.src.2
  have eq := p.meta_r w hj
  have hr := reciprocal_lt (8*w) (p.q j).toNat
  have rd := metaRead D t D.hw (show 16837+j < 16965 by omega) (by
    rw [eq,toNat_ofNat_lt (hr.trans_le (Nat.pow_le_pow_right (by decide) (by have := D.hw;omega)))]
    exact hr)
  rwa [meta_offset L small,← eq]

theorem read_keep (D : Device p w d P L f) (t : Id p) (hj : j < p.target) :
    Load (P.env t) (Block.ro 1) P.init (.sp .global) 8
      (off (u (L.inAddrs 1) + shl64 (u j) 3) (8*5)).toNat (u (p.keep j)).toNat := by
  have small := hj.trans_le (p.dst.2.trans p.src.2)
  have rd := meta64 D t (5+j) (by omega)
  rwa [meta_offset L small,← p.meta_keep w hj]

theorem table_length (D : Device p w d P L f) (t : Id p) (b : Bool) :
    Load (P.env t) (Block.ro 1) P.init (.sp .global) 8
      (off (u (L.inAddrs 1)) (if b then 8 else 0)).toNat (u (p.num b)).toNat := by
  cases b
  · have eq := meta64 D t 0 (by decide)
    rw [addPtr,show u (8*0) = 0 from rfl,UInt64.add_zero] at eq
    exact eq
  · exact meta64 D t 1 (by decide)

theorem no_digits (D : Device p w d P L f) (t : Id p) :
    Load (P.env t) (Block.ro 1) P.init (.sp .global) 8
      (off (u (L.inAddrs 1)) 24).toNat 0 := by
  have h := meta64 D t 3 (by decide)
  rw [show p.metadata w 3 = 0 from rfl] at h
  exact h

end SigabaNeo.Lattices.GPU.Project
