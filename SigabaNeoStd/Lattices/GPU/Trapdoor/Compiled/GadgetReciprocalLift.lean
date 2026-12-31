import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReciprocalCode

/-!
# Instructions 197 to 216 of gadget_kernel

The block converts the public lift factor `liftNorm` and the factor one as two-word
integers with a zero high word, multiplies them upward and downward, and leaves the
reciprocal pair `Double.PTX.denominator liftNorm 1` in registers 177 and 185. It also
leaves the two scaled high words in registers 168 and 179, which the digit reciprocals
read later. Registers outside 166 to 185 are untouched.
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
    {s : Thread} {C : List PInstr} {ρ : SymRegs}

/-- The two scaled high words, in registers 168 and 179, above the kept registers. -/
def carried (ρ : SymRegs) : SymRegs := (168,u (carry .rp))::(179,u (carry .rm))::ρ

/-- Registers on arrival at instruction 217: the reciprocal pair in registers 177 and
185, the scaled high words, the three integer constants and the word of one. -/
def lifted (ρ : SymRegs) : SymRegs :=
  (177,u (pair liftNorm 1).1)::(185,u (pair liftNorm 1).2)::(168,u (carry .rp))::
    (179,u (carry .rm))::(166,u 0)::(169,u liftNorm)::(172,u 1)::(176,u oneWord)::ρ

/-- The arrival registers hold the scaled high words above the other registers. -/
theorem lifted_carried {z : Thread} {pc : ℕ} (h : Abs z pc (lifted ρ)) :
    Abs z pc (carried ((177,u (pair liftNorm 1).1)::(185,u (pair liftNorm 1).2)::
      (166,u 0)::(169,u liftNorm)::(172,u 1)::(176,u oneWord)::ρ)) := by
  refine h.sub fun r v k => ?_
  simp only [carried,lifted,look,Bool.cond_eq_ite,Nat.beq_eq] at k ⊢
  split_ifs at k ⊢ <;> first | exact k | omega

/-- Instructions 197 to 216 leave the reciprocal pair of the lift in registers 177 and
185. -/
theorem lift (hc : (P.env t).code = C) (K : LiftCode C) (hw : (P.env t).window = 0)
    (hρ : ∀ a ∈ ρ, a.1 < 166 ∨ 185 < a.1) (hs : Abs s 197 ρ) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 217 (lifted ρ) := by
  have one : (1:ℕ) < 2^64 := by decide
  have zero : (0:ℕ) < 2^64 := by decide
  have w := words liftNorm_pos ⟨Nat.one_pos,one⟩
  have z := split zero
  have c := carry_exact
  have r : Reach P t R M N s 197 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 166) (ws := [0]) (v := 0)
    (K.get rfl) rfl ⟨zero,trivial⟩ rfl rfl rfl zero
  have r := r.next fun _ hy => step hy hc hw (dst := 167) (ws := [0]) (v := fromWord .rp 0)
    (K.get rfl) rfl ⟨zero,trivial⟩ rfl z.up rfl z.upLt
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rn) (dst := 168)
    (ws := [fromWord .rp 0,scale64]) (v := carry .rp) c.2 rfl (K.get rfl) rfl
    ⟨z.upLt,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 169) (ws := [liftNorm]) (v := liftNorm)
    (K.get rfl) rfl ⟨liftNorm_pos.2,trivial⟩ rfl rfl rfl liftNorm_pos.2
  have r := r.next fun _ hy => step hy hc hw (dst := 170) (ws := [liftNorm])
    (v := fromWord .rp liftNorm) (K.get rfl) rfl ⟨liftNorm_pos.2,trivial⟩ rfl w.first.up rfl
    w.first.upLt
  have r := r.next fun _ hy => flt hy hc hw (o := .add) (m := .rp) (dst := 171)
    (ws := [carry .rp,fromWord .rp liftNorm]) (v := wide .rp liftNorm) w.first.upper rfl
    (K.get rfl) rfl ⟨carry_lt _,w.first.upLt,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 172) (ws := [1]) (v := 1)
    (K.get rfl) rfl ⟨one,trivial⟩ rfl rfl rfl one
  have r := r.next fun _ hy => step hy hc hw (dst := 173) (ws := [1]) (v := fromWord .rp 1)
    (K.get rfl) rfl ⟨one,trivial⟩ rfl w.second.up rfl w.second.upLt
  have r := r.next fun _ hy => flt hy hc hw (o := .add) (m := .rp) (dst := 174)
    (ws := [carry .rp,fromWord .rp 1]) (v := wide .rp 1) w.second.upper rfl
    (K.get rfl) rfl ⟨carry_lt _,w.second.upLt,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 175)
    (ws := [wide .rp liftNorm,wide .rp 1]) (v := product .rp liftNorm 1) w.highProduct rfl
    (K.get rfl) rfl ⟨wide_lt _ _,wide_lt _ _,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 176) (ws := [oneWord]) (v := oneWord)
    (K.get rfl) rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => flt hy hc hw (o := .div) (m := .rm) (dst := 177)
    (ws := [oneWord,product .rp liftNorm 1]) (v := (pair liftNorm 1).1) w.lower
    (pair_fst _ _) (K.get rfl) rfl ⟨by decide,product_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 178) (ws := [0]) (v := fromWord .rm 0)
    (K.get rfl) rfl ⟨zero,trivial⟩ rfl z.down rfl z.downLt
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rn) (dst := 179)
    (ws := [fromWord .rm 0,scale64]) (v := carry .rm) c.1 rfl (K.get rfl) rfl
    ⟨z.downLt,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 180) (ws := [liftNorm])
    (v := fromWord .rm liftNorm) (K.get rfl) rfl ⟨liftNorm_pos.2,trivial⟩ rfl w.first.down
    rfl w.first.downLt
  have r := r.next fun _ hy => flt hy hc hw (o := .add) (m := .rm) (dst := 181)
    (ws := [carry .rm,fromWord .rm liftNorm]) (v := wide .rm liftNorm) w.first.lower rfl
    (K.get rfl) rfl ⟨carry_lt _,w.first.downLt,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 182) (ws := [1]) (v := fromWord .rm 1)
    (K.get rfl) rfl ⟨one,trivial⟩ rfl w.second.down rfl w.second.downLt
  have r := r.next fun _ hy => flt hy hc hw (o := .add) (m := .rm) (dst := 183)
    (ws := [carry .rm,fromWord .rm 1]) (v := wide .rm 1) w.second.lower rfl
    (K.get rfl) rfl ⟨carry_lt _,w.second.downLt,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 184)
    (ws := [wide .rm liftNorm,wide .rm 1]) (v := product .rm liftNorm 1) w.lowProduct rfl
    (K.get rfl) rfl ⟨wide_lt _ _,wide_lt _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .div) (m := .rp) (dst := 185)
    (ws := [oneWord,product .rm liftNorm 1]) (v := (pair liftNorm 1).2) w.upper
    (pair_snd _ _) (K.get rfl) rfl ⟨by decide,product_lt _ _ _,trivial⟩ rfl
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,trim hz [(177,u (pair liftNorm 1).1),(185,u (pair liftNorm 1).2),
    (168,u (carry .rp)),(179,u (carry .rm)),(166,u 0),(169,u liftNorm),(172,u 1),
    (176,u oneWord)] ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by reciprocal_keep) hρ⟩

/-- The lift pair is the denominator pair of the model at the lift factors. -/
theorem lift_pair : pair liftNorm 1 = denominator (Geometric.normAt 2 30) 1 := by
  rw [liftNorm_eq]
  exact pair_eq liftNorm_pos.2 (by decide)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Reciprocal
