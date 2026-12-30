import SigabaNeoStd.Lattices.GPU.Run.Project.U32.Start

namespace SigabaNeo.Lattices.GPU.Project.U32
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw
variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N M : Mem} {j : ℕ}


def loadRegs (t : Id p) (L : Layout) (j : ℕ) : SymRegs :=
  (57,1)::(55,address 4 L false t j)::srcRegs t L j

def raw (f : Data) (t : Id p) (j : ℕ) := low32 (f (j*p.count+idx t))
def valRegs (t : Id p) (L : Layout) (f : Data) (j : ℕ) : SymRegs :=
  (58,raw f t j)::srcRegs t L j

theorem read (D : Narrow p P L f) (ha : Active t) (hj : j < p.source)
    (h : Abs s 49 (srcRegs t L j)) :
    ∃ a, First P t 4 f s a blank ∧ Abs a 68 (valRegs t L f j) := by
  obtain ⟨a,r₀,h₀⟩ := straight (R := Block.ro 1) (M := P.init) (N := work p 4 P f)
    h (D.codeEq t) (D.window t) 14 (fields 4 p L false j) (loadRegs t L j) rfl
    ⟨field_read D t false hj 1 (by decide),field_read D t false hj 0 (by decide),
     field_read D t false hj 2 (by decide),field_read D t false hj 3 (by decide),
     width_read D t false hj,by live⟩
  obtain ⟨b,r₁,h₁⟩ := taken (R := Block.ro 1) (M := P.init) (N := work p 4 P f)
    h₀ (D.codeEq t) (p := 57) (dest := 65) (v := 1) rfl rfl (by decide)
  obtain ⟨c,r₂,h₂⟩ := straight (R := Block.ro 1) (M := P.init) (N := work p 4 P f)
    h₁ (D.codeEq t) (D.window t) 1 [raw f t j] (valRegs t L f j) rfl
    ⟨input D ha hj,by live⟩
  obtain ⟨a',r₃,h₃⟩ := branch (R := Block.ro 1) (M := P.init) (N := work p 4 P f)
    h₂ (D.codeEq t) (g := none) (dest := 68) rfl rfl
  exact ⟨_,r₀.before (r₁.before (r₂.before r₃)),h₃⟩

theorem reduced (fits : p.Fits 4) (hj : j < p.source) (f : Data) (t : Id p) :
    reduce32 (raw f t j) (p.q j) (u (reciprocal 32 (p.q j).toNat)) =
      p.value 4 f (idx t) j := by
  have h : (raw f t j).toNat < 2^32 := by
    rw [raw,low32_toNat];exact Nat.mod_lt _ (by decide)
  have e := reduce32_eq h (p.pos _ hj) (fits _ hj)
  unfold u at e
  rw [UInt64.ofNat_toNat,UInt64.ofNat_toNat,← UInt64.toNat_mod,UInt64.ofNat_toNat] at e
  exact e

theorem local_addr (b : Bool) (hj : j < 64) :
    (u (if b then 2359552 else 2359296) + shl64 (u j) 2).toNat = locAddr 4 b j := by
  have hs : shl64 (u j) 2 = u (j*4) :=
    shl_ofNat (k := j) (s := 2) (by decide) (by change j*4 < 2^64;omega)
  rw [hs,← UInt64.ofNat_add,toNat_ofNat_lt (by split_ifs <;> omega)]
  cases b <;> simp [locAddr,offset]; omega

def inv (t : Id p) (L : Layout) (j : ℕ) (s : Thread) :=
  Abs s (if j < p.source then 49 else 85) (srcRegs t L j)

theorem iteration (D : Narrow p P L f) (ha : Active t) (hj : j < p.source)
    (h : inv t L j s) :
    ∃ a, First P t 4 f s a (privateWord 4 t false j) ∧ inv t L (j+1) a := by
  rw [inv,ite_eq_left hj] at h
  obtain ⟨a,r₀,h₀⟩ := read D ha hj h
  have st := store D t false hj
  rw [← local_addr false (hj.trans_le p.src.2),← reduced D.fits hj] at st
  have free := src_free 4 t j
  have eq := written_one (privateWord 4 t false j)
  have hl := test_next hj (by have := p.src.2;omega)
  let out : SymRegs := (72,if j+1 < p.source then 1 else 0)::srcRegs t L (j+1)
  obtain ⟨b,r₁,h₁⟩ := block (R := Block.ro 1) (M := P.init) (N := work p 4 P f)
    h₀ (D.codeEq t) (D.window t) 16
    [p.q j,u (reciprocal 32 (p.q j).toNat)] [privateWord 4 t false j] out rfl
    (by rw [eq];exact free)
    ⟨read_q D t hj,read_r D t hj,st,congrArg some hl,congrArg some (increment j),by live⟩
  rw [eq] at r₁
  obtain ⟨c,r₂,h₂⟩ := repeatIf (R := Block.ro 1) (M := P.init) (N := work p 4 P f)
    (j+1 < p.source) h₁ (D.codeEq t) (dst := 49) rfl (by live)
  exact ⟨_,r₀.before (r₁.after r₂ free),h₂⟩

theorem source (D : Narrow p P L f) (ha : Active t) (h : Abs s 49 (srcRegs t L 0)) :
    ∃ a, First P t 4 f s a (plane 4 t false) ∧ Abs a 85 (srcRegs t L p.source) := by
  have start : inv t L 0 s := by rw [inv,ite_eq_left p.src.1];exact h
  obtain ⟨a,run,finish⟩ := Lane.mapStores (n := p.source) (inv t L) (privateWord 4 t false)
    (fun _ hj _ => iteration D ha hj) (fun j _ => src_free 4 t j) start
  rw [inv,ite_eq_right (Nat.lt_irrefl _)] at finish
  exact ⟨a,run,finish⟩

end SigabaNeo.Lattices.GPU.Project.U32
