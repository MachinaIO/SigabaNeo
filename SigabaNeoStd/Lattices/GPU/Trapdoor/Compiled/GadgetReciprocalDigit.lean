import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReciprocalLift

/-!
# Instructions 2666 to 2678 of gadget_kernel

The block converts the two digit factors in registers 2256 and 2260 as two-word integers
with a zero high word, reusing the scaled high words in registers 168 and 179. It
multiplies them downward and upward and leaves the reciprocal pair
`Double.PTX.denominator a b` in registers 2398 and 2392. Registers outside 2386 to 2398
are untouched. Control leaves the block at instruction 2679, which belongs to the bound
check of the next proposal.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Reciprocal
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (Reach)
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {C : List PInstr} {ρ : SymRegs} {a b : ℕ}

/-- The inputs of the block: the first factor in register 2256 and the second factor in
register 2260, above the scaled high words and the registers that are kept. -/
def factors (a b : ℕ) (ρ : SymRegs) : SymRegs := (2256,u a)::(2260,u b)::carried ρ

/-- The four input registers are outside the written registers. -/
theorem outer (hρ : ∀ x ∈ ρ, x.1 < 2386 ∨ 2398 < x.1) :
    ∀ x ∈ factors a b ρ, x.1 < 2386 ∨ 2398 < x.1 := by
  intro x hx
  simp only [factors,carried,List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | hx
  · exact Or.inl (by decide : 2256 < 2386)
  · exact Or.inl (by decide : 2260 < 2386)
  · exact Or.inl (by decide : 168 < 2386)
  · exact Or.inl (by decide : 179 < 2386)
  · exact hρ x hx

/-- Registers on arrival at instruction 2679: the reciprocal pair in registers 2398 and
2392 above the inputs. -/
def inverted (a b : ℕ) (ρ : SymRegs) : SymRegs :=
  (2398,u (pair a b).1)::(2392,u (pair a b).2)::factors a b ρ

/-- Instructions 2666 to 2678 leave the reciprocal pair of the two factors in registers
2398 and 2392. -/
theorem digit (hc : (P.env t).code = C) (K : DigitCode C) (hw : (P.env t).window = 0)
    (ha : 0 < a ∧ a < 2^64) (hb : 0 < b ∧ b < 2^64)
    (hρ : ∀ x ∈ ρ, x.1 < 2386 ∨ 2398 < x.1) (hs : Abs s 2666 (factors a b ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 2679 (inverted a b ρ) := by
  have w := words ha hb
  have r : Reach P t R M N s 2666 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 2386) (ws := [b]) (v := fromWord .rm b)
    (K.get rfl) rfl ⟨hb.2,trivial⟩ rfl w.second.down rfl w.second.downLt
  have r := r.next fun _ hy => flt hy hc hw (o := .add) (m := .rm) (dst := 2387)
    (ws := [carry .rm,fromWord .rm b]) (v := wide .rm b) w.second.lower rfl
    (K.get rfl) rfl ⟨carry_lt _,w.second.downLt,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 2388) (ws := [a]) (v := fromWord .rm a)
    (K.get rfl) rfl ⟨ha.2,trivial⟩ rfl w.first.down rfl w.first.downLt
  have r := r.next fun _ hy => flt hy hc hw (o := .add) (m := .rm) (dst := 2389)
    (ws := [carry .rm,fromWord .rm a]) (v := wide .rm a) w.first.lower rfl
    (K.get rfl) rfl ⟨carry_lt _,w.first.downLt,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 2390)
    (ws := [wide .rm a,wide .rm b]) (v := product .rm a b) w.lowProduct rfl
    (K.get rfl) rfl ⟨wide_lt _ _,wide_lt _ _,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 2391) (ws := [oneWord]) (v := oneWord)
    (K.get rfl) rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .div) (m := .rp) (dst := 2392)
    (ws := [oneWord,product .rm a b]) (v := (pair a b).2) w.upper (pair_snd _ _)
    (K.get rfl) rfl ⟨by decide,product_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 2393) (ws := [b]) (v := fromWord .rp b)
    (K.get rfl) rfl ⟨hb.2,trivial⟩ rfl w.second.up rfl w.second.upLt
  have r := r.next fun _ hy => flt hy hc hw (o := .add) (m := .rp) (dst := 2394)
    (ws := [carry .rp,fromWord .rp b]) (v := wide .rp b) w.second.upper rfl
    (K.get rfl) rfl ⟨carry_lt _,w.second.upLt,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 2395) (ws := [a]) (v := fromWord .rp a)
    (K.get rfl) rfl ⟨ha.2,trivial⟩ rfl w.first.up rfl w.first.upLt
  have r := r.next fun _ hy => flt hy hc hw (o := .add) (m := .rp) (dst := 2396)
    (ws := [carry .rp,fromWord .rp a]) (v := wide .rp a) w.first.upper rfl
    (K.get rfl) rfl ⟨carry_lt _,w.first.upLt,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 2397)
    (ws := [wide .rp a,wide .rp b]) (v := product .rp a b) w.highProduct rfl
    (K.get rfl) rfl ⟨wide_lt _ _,wide_lt _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .div) (m := .rm) (dst := 2398)
    (ws := [oneWord,product .rp a b]) (v := (pair a b).1) w.lower (pair_fst _ _)
    (K.get rfl) rfl ⟨by decide,product_lt _ _ _,trivial⟩ rfl
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,trim hz [(2398,u (pair a b).1),(2392,u (pair a b).2)] ⟨rfl,rfl,trivial⟩
    (by reciprocal_keep) (outer hρ)⟩

/-- The digit pair is the denominator pair of the model at the two factors. -/
theorem digit_pair (ha : a < 2^64) (hb : b < 2^64) : pair a b = denominator a b :=
  pair_eq ha hb

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Reciprocal
