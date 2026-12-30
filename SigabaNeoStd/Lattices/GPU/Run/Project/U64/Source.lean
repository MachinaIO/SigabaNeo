import SigabaNeoStd.Lattices.GPU.Run.Project.U64.Start

namespace SigabaNeo.Lattices.GPU.Project.U64
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw
variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N M : Mem} {j : ℕ}


def loadRegs (t : Id p) (L : Layout) (j : ℕ) : SymRegs :=
  (56,0)::(54,address 8 L false t j)::srcRegs t L j

def raw (f : Data) (t : Id p) (j : ℕ) := f (j*p.count+idx t)
def valRegs (t : Id p) (L : Layout) (f : Data) (j : ℕ) : SymRegs :=
  (57,raw f t j)::srcRegs t L j

theorem read (D : Wide p P L f) (ha : Active t) (hj : j < p.source)
    (h : Abs s 48 (srcRegs t L j)) :
    ∃ a, First P t 8 f s a blank ∧ Abs a 67 (valRegs t L f j) := by
  obtain ⟨a,r₀,h₀⟩ := straight (R := Block.ro 1) (M := P.init) (N := work p 8 P f)
    h (D.codeEq t) (D.window t) 14 (fields 8 p L false j) (loadRegs t L j) rfl
    ⟨field_read D t false hj 1 (by decide),field_read D t false hj 0 (by decide),
     field_read D t false hj 2 (by decide),field_read D t false hj 3 (by decide),
     width_read D t false hj,by live⟩
  obtain ⟨b,r₁,h₁⟩ := fall (R := Block.ro 1) (M := P.init) (N := work p 8 P f)
    h₀ (D.codeEq t) (p := 56) (dest := 64) rfl rfl
  obtain ⟨c,r₂,h₂⟩ := branch (R := Block.ro 1) (M := P.init) (N := work p 8 P f)
    h₁ (D.codeEq t) (g := none) (dest := 66) rfl rfl
  obtain ⟨a',r₃,h₃⟩ := straight (R := Block.ro 1) (M := P.init) (N := work p 8 P f)
    h₂ (D.codeEq t) (D.window t) 1 [raw f t j] (valRegs t L f j) rfl
    ⟨input D ha hj,by live⟩
  exact ⟨_,r₀.before (r₁.before (r₂.before r₃)),h₃⟩

theorem reduced (hj : j < p.source) (f : Data) (t : Id p) :
    reduce64 (raw f t j) (p.q j) (u (reciprocal 64 (p.q j).toNat)) =
      p.value 8 f (idx t) j := by
  have e := reduce64_eq (raw f t j).toNat_lt (p.pos _ hj) (p.q j).toNat_lt
  unfold u at e
  rw [UInt64.ofNat_toNat,UInt64.ofNat_toNat,← UInt64.toNat_mod,UInt64.ofNat_toNat] at e
  exact e

theorem local_addr (b : Bool) (hj : j < 64) :
    (u (if b then 2359808 else 2359296) + shl64 (u j) 3).toNat = locAddr 8 b j := by
  have hs : shl64 (u j) 3 = u (j*8) :=
    shl_ofNat (k := j) (s := 3) (by decide) (by change j*8 < 2^64;omega)
  rw [hs,← UInt64.ofNat_add,toNat_ofNat_lt (by split_ifs <;> omega)]
  cases b <;> simp [locAddr,offset]; omega

def inv (t : Id p) (L : Layout) (j : ℕ) (s : Thread) :=
  Abs s (if j < p.source then 48 else 82) (srcRegs t L j)

theorem iteration (D : Wide p P L f) (ha : Active t) (hj : j < p.source)
    (h : inv t L j s) :
    ∃ a, First P t 8 f s a (privateWord 8 t false j) ∧ inv t L (j+1) a := by
  rw [inv,ite_eq_left hj] at h
  obtain ⟨a,r₀,h₀⟩ := read D ha hj h
  have st := store D t false hj
  rw [← local_addr false (hj.trans_le p.src.2),← reduced hj] at st
  have free := src_free 8 t j
  have eq := written_one (privateWord 8 t false j)
  have hl := test_next hj (by have := p.src.2;omega)
  let out : SymRegs := (69,if j+1 < p.source then 1 else 0)::srcRegs t L (j+1)
  obtain ⟨b,r₁,h₁⟩ := block (R := Block.ro 1) (M := P.init) (N := work p 8 P f)
    h₀ (D.codeEq t) (D.window t) 14
    [u (reciprocal 64 (p.q j).toNat),p.q j] [privateWord 8 t false j] out rfl
    (by rw [eq];exact free)
    ⟨read_r D t hj,read_q D t hj,st,congrArg some hl,congrArg some (increment j),by live⟩
  rw [eq] at r₁
  obtain ⟨c,r₂,h₂⟩ := repeatIf (R := Block.ro 1) (M := P.init) (N := work p 8 P f)
    (j+1 < p.source) h₁ (D.codeEq t) (dst := 48) rfl (by live)
  exact ⟨_,r₀.before (r₁.after r₂ free),h₂⟩

theorem source (D : Wide p P L f) (ha : Active t) (h : Abs s 48 (srcRegs t L 0)) :
    ∃ a, First P t 8 f s a (plane 8 t false) ∧ Abs a 82 (srcRegs t L p.source) := by
  have start : inv t L 0 s := by rw [inv,ite_eq_left p.src.1];exact h
  obtain ⟨a,run,finish⟩ := Lane.mapStores (n := p.source) (inv t L) (privateWord 8 t false)
    (fun _ hj _ => iteration D ha hj) (fun j _ => src_free 8 t j) start
  rw [inv,ite_eq_right (Nat.lt_irrefl _)] at finish
  exact ⟨a,run,finish⟩

end SigabaNeo.Lattices.GPU.Project.U64
