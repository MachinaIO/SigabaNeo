import SigabaNeoStd.Lattices.GPU.Run.Concat.Grid
import SigabaNeoStd.Lattices.GPU.Run.Raw.IO

namespace SigabaNeo.Lattices.GPU.Concat
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw
abbrev Layout := Native.Layout
abbrev Data := Bool → ℕ → UInt64
def slot (b : Bool) : Fin 2 := ⟨b.toNat,by cases b <;> decide⟩

namespace Param

variable (p : Param)

def inputs (f : Data) : Native.Inputs :=
  ![array p.width (p.count false) (f false),array p.width (p.count true) (f true)]
def sizes : Native.Sizes := fun _ => p.width*p.total
def output (f : Data) : ByteArray := array p.width p.total (p.get 0 f)
def call (f : Data) := Native.call p.gx p.gy p.gz 256 (p.inputs f) p.sizes

def offset (dest : Bool) (z : ℕ) :=
  if dest then p.limb z * p.dst.polys +
    p.startR (p.side z)*p.dst.cols + p.startC (p.side z)
  else p.limb z * (p.a (p.side z)).polys

def base (L : Layout) (dest : Bool) (z : ℕ) :=
  (if dest then L.outAddrs 0 else L.inAddrs (slot (p.side z))) +
    p.width*(p.offset dest z * p.degree)

def colsFor (dest : Bool) (z : ℕ) :=
  if dest then p.dst.cols else (p.a (p.side z)).cols

def descriptor (L : Layout) (dest : Bool) (z : ℕ) :=
  field p.width (p.base L dest z) (p.colsFor dest z) p.degree (p.limb z)
    (p.modulus (p.limb z))

/-- RawCopyBatch has two arrays of 16 six-word records, followed by
16 column counts and 16 polynomial counts. Unused records are zeroed. -/
def batch (L : Layout) (i : ℕ) :=
  let j := if i < 192 then i/6%16 else i%16
  if j < p.gz.toNat then
    if i < 192 then p.descriptor L (decide (96 ≤ i)) j (i%6)
    else if i < 208 then u (p.a (p.side j)).cols else u (p.a (p.side j)).polys
  else 0

def bind : Binding 2 1 :=
  ⟨fun L => [Native.words 224 (p.batch L),p.degree,0],decide (p.axis = .diagonal)⟩

theorem desc (L : Layout) (dest : Bool) {z a : ℕ} (hz : z < p.gz.toNat) (ha : a < 6) :
    p.batch L ((if dest then 96 else 0)+6*z+a) = p.descriptor L dest z a := by
  have h : z < 16 := by have := p.gzMax;rw [p.zeq] at hz;omega
  unfold batch
  cases dest <;>
    simp only [Bool.false_eq_true,↓reduceIte,show 0+6*z+a < 192 by omega,
      show 96+6*z+a < 192 by omega,show (0+6*z+a)/6%16 = z by omega,
      show (96+6*z+a)/6%16 = z by omega,show (0+6*z+a)%6 = a by omega,
      show (96+6*z+a)%6 = a by omega,hz,show ¬96 ≤ 0+6*z+a by omega,
      show 96 ≤ 96+6*z+a by omega,decide_true,decide_false]

theorem columns (L : Layout) {z : ℕ} (hz : z < p.gz.toNat) :
    p.batch L (192+z) = u (p.a (p.side z)).cols := by
  have h : z < 16 := by have := p.gzMax;rw [p.zeq] at hz;omega
  simp [batch,show ¬192+z < 192 by omega,show 192+z < 208 by omega,
    show (192+z)%16 = z by omega,hz]

theorem polys (L : Layout) {z : ℕ} (hz : z < p.gz.toNat) :
    p.batch L (208+z) = u (p.a (p.side z)).polys := by
  have h : z < 16 := by have := p.gzMax;rw [p.zeq] at hz;omega
  simp [batch,show ¬208+z < 192 by omega,show ¬208+z < 208 by omega,
    show (208+z)%16 = z by omega,hz]

end Param

variable {p : Param} {t v : Id p}

def srcIndex (t : Id p) := (shape t).encode p.degree (cell t)
def dstIndex (t : Id p) := p.dst.encode p.degree (p.translate (side t) (cell t))
def writes (t : Id p) (l : Loc) := Active t ∧ bytes 6 (p.width*dstIndex t) p.width l

theorem unique (l : Loc) (h : writes t l) (g : writes v l) : t = v := by
  have eq := congrArg (p.dst.decode p.degree) (bytes.unique h.2 g.2)
  have ht := active_cell h.1
  have hv := active_cell g.1
  unfold dstIndex at eq
  rw [Dim.decode_encode (Param.translate_valid ht),Dim.decode_encode (Param.translate_valid hv)] at eq
  have own := congrArg p.owner eq
  rw [Param.owner_translate ht,Param.owner_translate hv] at own
  have e := Option.some.inj own
  have back := congrArg (p.untranslate (side t)) eq
  rw [p.untranslate_translate,e,p.untranslate_translate] at back
  exact index_eq e back

theorem free (t : Id p) (l : Loc) (h : writes t l) : ¬Block.ro 1 l := by
  rcases h with ⟨_,_,_,rfl⟩
  simp [Block.ro,isWritableAllocIdx]

theorem uncovered {j : ℕ} (hj : j < p.sizes 0) (f : Data)
    (hw : ¬∃ t : Id p, writes t (.heap 6 j)) :
    p.bind.clear = true ∧ ((p.output f).data.getD j 0).toNat = 0 := by
  have hi : j/p.width < p.total := Nat.div_lt_of_lt_mul hj
  have pos : 0 < p.width := by have := p.hw;omega
  let v := p.dst.decode p.degree (j/p.width)
  have hv : p.valid v := Dim.contains_decode hi
  have hole : p.owner v = none := by
    cases e : p.owner v with
    | none => rfl
    | some b =>
      obtain ⟨ha,eq⟩ := Param.owned hv e
      obtain ⟨t,active,hs,hc⟩ := assigned ha
      apply False.elim
      apply hw
      refine ⟨t,active,j%p.width,Nat.mod_lt _ pos,?_⟩
      rw [dstIndex,hc,hs,eq,show p.dst.encode p.degree v = j/p.width from
        p.dst.encode_decode _ _,Nat.div_add_mod]
  have clear : p.get 0 f (j/p.width) = 0 := by
    unfold Param.get;change p.owner (p.dst.decode p.degree (j/p.width)) = none at hole
    simp only [hole]
  have read := byte (f := p.get 0 f) p.hw hi (Nat.mod_lt j pos)
  rw [Nat.div_add_mod,clear] at read
  exact ⟨decide_eq_true (Param.gap hv hole),read.trans (by
    rcases p.hw with h|h <;> simp [truncate,h,bits,low32_toNat])⟩

end SigabaNeo.Lattices.GPU.Concat
