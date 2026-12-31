import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttCoordinates
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttInverseControl

/-!
# The four strided copies into the inverse transform tile
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Transform

namespace Inverse

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {a : Thread} {pc : ℕ} {ρ : SymRegs}

/-- Each branch on the element size takes the 4-byte path, then
skips the instruction for an 8-byte matrix. -/
private theorem narrow {r d k : ℕ} {v ptr : UInt64}
    (hk : Loaded P t) (ha : Abs a pc ρ)
    (test : ntt_inverse_kernel.body[pc]? = some (some (r,true),.bra (pc+2)))
    (chosen : look ρ r = some 1)
    (rd : ntt_inverse_kernel.body[pc+2]? =
      some (none,.ld .weak .generic 4 [d] (.disp k 64 0)))
    (address : look ρ k = some ptr)
    (hv : Load (P.env t) R M .generic 4 ptr.toNat v.toNat)
    (skip : ntt_inverse_kernel.body[pc+3]? = some (none,.bra (pc+5))) :
    Reached P t R M N a (pc+5) ((d,v)::ρ) := by
  have go := (Reached.start (P := P) (t := t) (R := R) (M := M) (N := N) ha).taken
    hk 1 test chosen (by decide)
  refine Reached.jump (ρ := (d,v)::ρ) (pc := pc+3) ?_ hk skip
  refine go.bind fun s hs => ?_
  have ad : Block.src ρ (.disp k 64 0) = some ptr := by
    change (look ρ k).map (fun u => off u 0) = _
    rw [address]
    rfl
  exact ⟨_,Lane.load hs.1 (by rw [hk.code,hs.2.1]; exact rd)
    (src_ok hs hk.window ad) hv,hs.set d v⟩

private theorem moveIndex {i : ℕ} (hi : i < 1024) :
    low32 (low32 (u i + 0)) = u i := by
  rw [UInt64.add_zero,low32_ofNat (by omega),low32_ofNat (by omega)]

variable {rows count packed p : ℕ} [Fact p.Prime] {heap : List Alloc} {b : Ports}
  {tab : Table p} {x : ℕ → ZMod p}

/-- A thread fills precisely slots g, g+256, g+512, g+768. -/
theorem fill (t : Id rows count) (h : Input packed heap false t.1 b tab x)
    (n : Resident tab false t.1.val (firstValues tab false x) N) :
    let P := machine rows count packed heap false
    let z := limb t.1
    let y := poly t.1
    let g := t.2.val
    ∀ a, Abs a 93 (coordinatesRegs false b p z y g) →
      ∃ a', Lane P t (source b false y) P.init N a a' (written (dataWrites t.1.val g)) ∧
        Abs a' 170 (kept g p (tailRegs false b z y g)) := by
  intro P z y g a ha
  let R := source b false y
  have hk : Loaded P t := ⟨rfl,(device rows count packed heap false).window t⟩
  have arr : Tile (P.env t) t.1.val := (device rows count packed heap false).shared t
  have hg : g < 256 := t.2.isLt
  have view := h.src t
  have free (i : ℕ) : ∀ l, written [slot t.1.val i] l → ¬R l :=
    single_free
  have startAddr : slotWord (u 1024) (u g) = u (1024+4*g) := firstSlot hg
  have index₁ := StageRoots.next hg
  have move₁ : low32 (low32 (low32 (256 + u g) + 0)) = u (g+256) := by
    rw [index₁,moveIndex (by omega)]
  obtain ⟨a₀,r₀,h₀⟩ := straight (P := P) (t := t) (R := R) (M := P.init) (N := N)
    ha hk.code hk.window 1 [] ((88,1)::coordinatesRegs false b p z y g) rfl
    (by live)
  obtain ⟨b₀,s₀,k₀⟩ := narrow (N := N) (r := 88) (d := 89) (k := 86) (v := value x g)
    hk h₀ rfl rfl rfl rfl (h.readCell t (by omega : g < 1024)) rfl
  let base := coordinatesRegs false b p z y g
  let one : SymRegs := [(91,1024),(92,u (1024+4*g)),(93,u (g+256)),(95,u (g+256)),
    (105,cellAddr b.src y (g+256)),(107,1)] ++ base
  have wr₀ := (n.data g (by omega)).store arr (by omega)
  rw [atSlot,← startAddr] at wr₀
  obtain ⟨a₁,r₁,h₁⟩ := block (P := P) (t := t) (R := R) (M := P.init) (N := N)
    k₀ hk.code hk.window 19 [4096,u b.src.addr,4096,4,4] [slot t.1.val g] one rfl (free g)
    ⟨wr₀,view.rowStep,view.pointer,view.colStep,view.stride,view.width,
     rfl,congrArg some startAddr,congrArg some index₁,congrArg some move₁,
     congrArg some (congrArg (fun j => u 4096*u y+u b.src.addr+u 4096*0+u 4*j) move₁),rfl,
     by live⟩
  obtain ⟨b₁,s₁,k₁⟩ := narrow (N := N) (r := 107) (d := 108) (k := 105) (v := value x (g+256))
    hk h₁ rfl rfl rfl rfl (h.readCell t (by omega : g+256 < 1024)) rfl
  have index₂ := add_u (by omega : (g+256)+256 < 2^32)
  have move₂ : low32 (low32 (low32 (u (g+256)+u 256) + 0)) = u (g+512) := by
    rw [index₂,moveIndex (by omega)]
  have slot₁ := nextSlot (n := g) rfl (by omega) rfl
  let two : SymRegs := [(109,1024),(110,u (1024+4*(g+256))),(111,u (g+512)),(113,u (g+512)),
    (123,cellAddr b.src y (g+512)),(125,1)] ++ one
  have wr₁ := (n.data (g+256) (by omega)).store arr (by omega)
  rw [atSlot,← slot₁] at wr₁
  obtain ⟨a₂,r₂,h₂⟩ := block (P := P) (t := t) (R := R) (M := P.init) (N := N)
    k₁ hk.code hk.window 18 [4096,u b.src.addr,4096,4,4] [slot t.1.val (g+256)] two rfl (free _)
    ⟨wr₁,view.rowStep,view.pointer,view.colStep,view.stride,view.width,
     rfl,congrArg some slot₁,congrArg some index₂,congrArg some move₂,
     congrArg some (congrArg (fun j => u 4096*u y+u b.src.addr+u 4096*0+u 4*j) move₂),rfl,
     by live⟩
  obtain ⟨b₂,s₂,k₂⟩ := narrow (N := N) (r := 125) (d := 126) (k := 123) (v := value x (g+512))
    hk h₂ rfl rfl rfl rfl (h.readCell t (by omega : g+512 < 1024)) rfl
  have index₃ := add_u (by omega : (g+512)+256 < 2^32)
  have move₃ : low32 (low32 (low32 (u (g+512)+u 256) + 0)) = u (g+768) := by
    rw [index₃,moveIndex (by omega)]
  have slot₂ := nextSlot (n := g+256) rfl (by omega) rfl
  let three : SymRegs := [(127,u (1024+4*(g+512))),(130,u (g+768)),
    (140,cellAddr b.src y (g+768)),(142,1)] ++ two
  have wr₂ := (n.data (g+512) (by omega)).store arr (by omega)
  rw [atSlot,← slot₂] at wr₂
  obtain ⟨a₃,r₃,h₃⟩ := block (P := P) (t := t) (R := R) (M := P.init) (N := N)
    k₂ hk.code hk.window 17 [4096,u b.src.addr,4096,4,4] [slot t.1.val (g+512)] three rfl (free _)
    ⟨wr₂,view.rowStep,view.pointer,view.colStep,view.stride,view.width,
     congrArg some slot₂,congrArg some move₃,
     congrArg some (congrArg (fun j => u 4096*u y+u b.src.addr+u 4096*0+u 4*j) move₃),rfl,
     by live⟩
  obtain ⟨b₃,s₃,k₃⟩ := narrow (N := N) (r := 142) (d := 143) (k := 140) (v := value x (g+768))
    hk h₃ rfl rfl rfl rfl (h.readCell t (by omega : g+768 < 1024)) rfl
  have slot₃ := nextSlot (n := g+512) rfl (by omega) rfl
  have wr₃ := (n.data (g+768) (by omega)).store arr (by omega)
  rw [atSlot,← slot₃] at wr₃
  obtain ⟨a₄,r₄,h₄⟩ := block (P := P) (t := t) (R := R) (M := P.init) (N := N)
    k₃ hk.code hk.window 2 [] [slot t.1.val (g+768)] (kept g p (tailRegs false b z y g))
    rfl (free _) ⟨wr₃,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some slot₃,trivial⟩
  refine ⟨a₄,r₀.before (s₀.before ?_),h₄⟩
  have step := r₁.append (s₁.before (r₂.append (s₂.before (r₃.append (s₃.before r₄)
    (free _))) (free _))) (free _)
  rw [← writes_eq]
  exact step

end Inverse

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
