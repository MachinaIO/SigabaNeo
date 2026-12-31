import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteTie
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteListing

/-!
# The tie triple in white

White runs instructions 157 to 175 after the ballot of instruction 156. The ballot is in
register 147, the bits of the earlier lanes in 19, the used triples in 25, the proposal code
in 61, the first triple of the warp in 22 and the tape in 6. The results occupy registers
148 to 164. Register 149 holds the new number of used triples, 153 the acceptance flag and
162 to 164 the three tape words.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Tie
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

def white : Site := ⟨157,147,19,25,61,22,6,148,2239,2217⟩

theorem white_code (sh w : ℕ) : Code white (listing sh w) :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem}
  {s : Thread} {m l u k q b : ℕ} {w : ℕ → ℕ}

/-- Instructions 157 to 175 of white. Registers below 148 and from 165 on are unchanged. -/
theorem white_run {sh g : ℕ} (hc : (P.env t).code = listing sh g) (h : Start white s m l u k q b)
    (loads : u + count m ≤ 24 → k = 2 → ∀ j < 3,
      Load (P.env t) R M (.sp .global) 8 (b + 8*triple q u m l + 8*j) (w j)) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧
      (∀ r, (r < 148 ∨ 165 ≤ r) → z.regs r = s.regs r) ∧
      ((24 < u + count m ∧ z.pc = 2239) ∨
        (u + count m ≤ 24 ∧ k ≠ 2 ∧ z.pc = 2217 ∧ z.regs 149 = some (u + count m) ∧
          z.regs 153 = some (if k = 1 then 1 else 0)) ∨
        (u + count m ≤ 24 ∧ k = 2 ∧ z.pc = 176 ∧ z.regs 149 = some (u + count m) ∧
          z.regs 162 = some (w 0) ∧ z.regs 163 = some (w 1) ∧ z.regs 164 = some (w 2))) := by
  obtain ⟨z,path,safe,frame,res⟩ := run (N := N) (white_code sh g) hc h loads
  refine ⟨z,path,safe,frame,?_⟩
  cases res with
  | cap high pc => exact .inl ⟨high,pc⟩
  | plain fit ne pc used flag => exact .inr (.inl ⟨fit,ne,pc,used,flag⟩)
  | tie fit eq pc used words =>
    exact .inr (.inr ⟨fit,eq,pc,used,words 0 (by decide),words 1 (by decide),
      words 2 (by decide)⟩)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Tie
