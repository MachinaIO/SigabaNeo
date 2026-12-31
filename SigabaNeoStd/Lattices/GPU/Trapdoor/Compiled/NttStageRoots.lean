import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttHeader
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttStageRoots.Words

/-!
# The root staging loop of the two compiled transforms

After its header every thread `g` of a block copies the multipliers with the
staged indices `g` and `g + 256` and their high Shoup words from the global
tables into the shared tile. The forward kernel runs lines 33 to 65 and the
inverse kernel lines 34 to 66. The guarded branch behind the first copy falls
through, since `g + 256` lies below the 512 staged roots. Both kernels reach
the next line with the registers of the header.

| forward | inverse | instructions |
| --- | --- | --- |
| 33..37 | 34..38 | global index and `ld.global.u64` of the multiplier |
| 38..42 | 39..43 | `st.shared.u32` to slot `1024 + g` |
| 43..48 | 44..49 | `ld.global.u32` of the high Shoup word, slot `1536 + g` |
| 49..51 | 50..52 | second index and the branch that is not taken |
| 52..65 | 53..66 | the same copies for the index `g + 256` |
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Transform

/-- The four staged words that thread `g` of block `c` writes. -/
def tableWrites (c g : ℕ) : List WriteSet :=
  [slot c (1024+g),slot c (1536+g),slot c (1024+(g+256)),slot c (1536+(g+256))]

namespace StageRoots

variable {rows count packed p : ℕ} [Fact p.Prime] {heap : List Alloc} {b : Ports}
  {tab : Table p} {x y : ℕ → ZMod p} {N : Mem}

/-- The words that the four loads return. -/
def loaded (tab : Table p) (f : Bool) (g : ℕ) : List UInt64 :=
  [factor tab f g,quotient tab f g,factor tab f (g+256),quotient tab f (g+256)]

theorem free {c g : ℕ} {f : Bool} (l : Loc) (h : written (tableWrites c g) l) :
    ¬ fixedInputs b f l := by
  rcases h with h|h|h|h|h
  · exact apart h
  · exact apart h
  · exact apart h
  · exact apart h
  · exact h.elim

omit [Fact p.Prime] in
theorem forward (t : Id rows count) (h : Input packed heap true t.1 b tab x)
    (n : Resident tab true t.1.val y N) :
    let P := machine rows count packed heap true
    ∀ a, Abs a 33 (header true b p (limb t.1) (poly t.1) t.2.val) →
      ∃ z, Lane P t (fixedInputs b true) P.init N a z (written (tableWrites t.1.val t.2.val)) ∧
        Abs z 66 (header true b p (limb t.1) (poly t.1) t.2.val) := by
  intro P a ha
  have hc : (P.env t).code = ntt_forward_kernel.body := rfl
  have hw : (P.env t).window = 0 := (device rows count packed heap true).window t
  have arr : Tile (P.env t) t.1.val := (device rows count packed heap true).shared t
  have hg : t.2.val < 256 := t.2.isLt
  have lo : t.2.val < 512 := by omega
  have up : t.2.val+256 < 512 := by omega
  have p₂ := power h t up
  have q₂ := high h t up
  have s₂ := keepPower n arr up
  have r₂ := keepHigh n arr up
  rw [← next hg] at p₂ q₂ s₂ r₂
  exact block (P := P) (t := t) (R := fixedInputs b true) (M := P.init) (N := N) ha hc hw 33
    (loaded tab true t.2.val) (tableWrites t.1.val t.2.val)
    (header true b p (limb t.1) (poly t.1) t.2.val) rfl free
    ⟨power h t lo,keepPower n arr lo,high h t lo,keepHigh n arr lo,
     congrArg some (inside hg),p₂,s₂,q₂,r₂,
     rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

omit [Fact p.Prime] in
theorem inverse (t : Id rows count) (h : Input packed heap false t.1 b tab x)
    (n : Resident tab false t.1.val y N) :
    let P := machine rows count packed heap false
    ∀ a, Abs a 34 (header false b p (limb t.1) (poly t.1) t.2.val) →
      ∃ z, Lane P t (fixedInputs b false) P.init N a z
          (written (tableWrites t.1.val t.2.val)) ∧
        Abs z 67 (header false b p (limb t.1) (poly t.1) t.2.val) := by
  intro P a ha
  have hc : (P.env t).code = ntt_inverse_kernel.body := rfl
  have hw : (P.env t).window = 0 := (device rows count packed heap false).window t
  have arr : Tile (P.env t) t.1.val := (device rows count packed heap false).shared t
  have hg : t.2.val < 256 := t.2.isLt
  have lo : t.2.val < 512 := by omega
  have up : t.2.val+256 < 512 := by omega
  have p₂ := power h t up
  have q₂ := high h t up
  have s₂ := keepPower n arr up
  have r₂ := keepHigh n arr up
  rw [← next hg] at p₂ q₂ s₂ r₂
  exact block (P := P) (t := t) (R := fixedInputs b false) (M := P.init) (N := N) ha hc hw 33
    (loaded tab false t.2.val) (tableWrites t.1.val t.2.val)
    (header false b p (limb t.1) (poly t.1) t.2.val) rfl free
    ⟨power h t lo,keepPower n arr lo,high h t lo,keepHigh n arr lo,
     congrArg some (inside hg),p₂,s₂,q₂,r₂,
     rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end StageRoots

/-- From the header to the line behind the root staging loop of either transform:
each thread stages its four table words and keeps the registers of the header. -/
theorem stageRoots {rows count packed p : ℕ} [Fact p.Prime] {heap : List Alloc} {f : Bool}
    {b : Ports} {tab : Transform.Table p} {x y : ℕ → ZMod p} {N : Mem} (t : Id rows count)
    (h : Input packed heap f t.1 b tab x) (n : Resident tab f t.1.val y N) :
    let P := machine rows count packed heap f
    ∀ a, Abs a (if f then 33 else 34) (header f b p (limb t.1) (poly t.1) t.2.val) →
      ∃ z, Lane P t (fixedInputs b f) P.init N a z (written (tableWrites t.1.val t.2.val)) ∧
        Abs z (if f then 66 else 67) (header f b p (limb t.1) (poly t.1) t.2.val) := by
  cases f
  · exact StageRoots.inverse t h n
  · exact StageRoots.forward t h n

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
