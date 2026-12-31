import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetIntervalCode

/-!
# Instructions 288 to 301 of gadget_kernel

The block converts the distance in registers 243 and 242 as a two-word integer, downward
and upward, scales both conversions by `2^-4`, squares them outward and multiplies the
squares by the reciprocal pair in registers 177 and 185. It leaves the endpoint words
`ends d a b` in registers 255 and 257, which are
`Double.PTX.inputsOf (Argument.gadget d a b 16)`. The lift uses the
factors `liftNorm` and `1`.

The four operands are read from any register list that holds them. The block writes
registers 244 to 257 only, so the whole list is kept below the two endpoint words.
Control leaves the block at instruction 302, the first instruction of the filter.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Interval
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (Reach)
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Reciprocal (scale64 pair pair_lt trim
  Keep)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {C : List PInstr} {ρ : SymRegs} {d a b : ℕ}

/-- Registers on arrival at instruction 302: the lower endpoint word in register
255 and the upper one in register 257, above the registers of the entry. -/
def liftEnds (d a b : ℕ) (ρ : SymRegs) : SymRegs :=
  (255,u (ends d a b).1)::(257,u (ends d a b).2)::ρ

/-- The arrival registers keep every register of the entry. -/
theorem liftEnds_keep {z : Thread} {pc : ℕ} (h : Abs z pc (liftEnds d a b ρ))
    (hρ : ∀ x ∈ ρ, x.1 < 244 ∨ 257 < x.1) : Abs z pc ρ := by
  refine h.sub fun r v k => ?_
  obtain ⟨x,hx,rfl⟩ := look_mem k
  have o := hρ x hx
  have n₁ : Nat.beq 255 x.1 = false := by
    cases e : Nat.beq 255 x.1
    · rfl
    · have := Nat.eq_of_beq_eq_true e
      omega
  have n₂ : Nat.beq 257 x.1 = false := by
    cases e : Nat.beq 257 x.1
    · rfl
    · have := Nat.eq_of_beq_eq_true e
      omega
  rw [liftEnds,look,n₁,look,n₂]
  exact k

/-- Instructions 288 to 301 leave the endpoint words of the distance `d` and the
factors `a` and `b` in registers 255 and 257. -/
theorem lift (hc : (P.env t).code = C) (K : LiftCode C) (hw : (P.env t).window = 0)
    (hd : d < 2^128) (ha : 0 < a ∧ a < 2^64) (hb : 0 < b ∧ b < 2^64)
    (hρ : ∀ x ∈ ρ, x.1 < 244 ∨ 257 < x.1)
    (high : look ρ 243 = some (u (d / 2^64))) (low : look ρ 242 = some (u (d % 2^64)))
    (lower : look ρ 177 = some (u (pair a b).1))
    (upper : look ρ 185 = some (u (pair a b).2)) (hs : Abs s 288 ρ) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 302 (liftEnds d a b ρ) := by
  have hh : d / 2^64 < 2^64 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hd
  have hl : d % 2^64 < 2^64 := Nat.mod_lt _ (by positivity)
  have w := words hd ha hb
  have live : Live ρ [(243,u (d / 2^64)),(242,u (d % 2^64)),(177,u (pair a b).1),
      (185,u (pair a b).2)] := ⟨high,low,lower,upper,trivial⟩
  have r : Reach P t R M N s 288 _ := ⟨s,Lane.nil s,focus hs live⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 244) (ws := [d / 2^64])
    (v := fromWord .rm (d / 2^64)) (K.get rfl) rfl ⟨hh,trivial⟩ rfl w.high.down rfl
    w.high.downLt
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rn) (dst := 245)
    (ws := [fromWord .rm (d / 2^64),scale64]) (v := top .rm d) w.topDown rfl
    (K.get rfl) rfl ⟨w.high.downLt,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 246) (ws := [d % 2^64])
    (v := fromWord .rm (d % 2^64)) (K.get rfl) rfl ⟨hl,trivial⟩ rfl w.low.down rfl
    w.low.downLt
  have r := r.next fun _ hy => flt hy hc hw (o := .add) (m := .rm) (dst := 247)
    (ws := [top .rm d,fromWord .rm (d % 2^64)]) (v := whole .rm d) w.wholeDown rfl
    (K.get rfl) rfl ⟨top_lt _ _,w.low.downLt,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rn) (dst := 248)
    (ws := [whole .rm d,scale4]) (v := scaled .rm d) w.scaledDown rfl
    (K.get rfl) rfl ⟨whole_lt _ _,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 249) (ws := [d / 2^64])
    (v := fromWord .rp (d / 2^64)) (K.get rfl) rfl ⟨hh,trivial⟩ rfl w.high.up rfl
    w.high.upLt
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rn) (dst := 250)
    (ws := [fromWord .rp (d / 2^64),scale64]) (v := top .rp d) w.topUp rfl
    (K.get rfl) rfl ⟨w.high.upLt,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 251) (ws := [d % 2^64])
    (v := fromWord .rp (d % 2^64)) (K.get rfl) rfl ⟨hl,trivial⟩ rfl w.low.up rfl
    w.low.upLt
  have r := r.next fun _ hy => flt hy hc hw (o := .add) (m := .rp) (dst := 252)
    (ws := [top .rp d,fromWord .rp (d % 2^64)]) (v := whole .rp d) w.wholeUp rfl
    (K.get rfl) rfl ⟨top_lt _ _,w.low.upLt,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rn) (dst := 253)
    (ws := [whole .rp d,scale4]) (v := scaled .rp d) w.scaledUp rfl
    (K.get rfl) rfl ⟨whole_lt _ _,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 254)
    (ws := [scaled .rm d,scaled .rm d]) (v := (squares d).1) w.squareDown (squares_fst d)
    (K.get rfl) rfl ⟨scaled_lt _ _,scaled_lt _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 255)
    (ws := [(squares d).1,(pair a b).1]) (v := (ends d a b).1) w.lower (ends_fst d a b)
    (K.get rfl) rfl ⟨(squares_lt d).1,(pair_lt a b).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 256)
    (ws := [scaled .rp d,scaled .rp d]) (v := (squares d).2) w.squareUp (squares_snd d)
    (K.get rfl) rfl ⟨scaled_lt _ _,scaled_lt _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 257)
    (ws := [(squares d).2,(pair a b).2]) (v := (ends d a b).2) w.upper (ends_snd d a b)
    (K.get rfl) rfl ⟨(squares_lt d).2,(pair_lt a b).2,trivial⟩ rfl
  obtain ⟨z,k,hz⟩ := r
  have far : ∀ r ∈ ([243,242,177,185] : List ℕ), r < 244 ∨ 257 < r := by decide
  exact ⟨z,k,settle (trim (lo := 244) (hi := 257) hz
    [(255,u (ends d a b).1),(257,u (ends d a b).2)] ⟨rfl,rfl,trivial⟩
    (by reciprocal_keep) (outer (ins := [(243,u (d / 2^64)),(242,u (d % 2^64)),
      (177,u (pair a b).1),(185,u (pair a b).2)]) hρ far)) live⟩

/-- The endpoint words of the lift are the inputs of the model at the lift factors. -/
theorem liftNorm_ends (d : ℕ) :
    ends d Reciprocal.liftNorm 1 =
      inputsOf (Argument.gadget d (Geometric.normAt 2 30) 1 16) := by
  rw [Reciprocal.liftNorm_eq]
  exact ends_eq Reciprocal.liftNorm_pos.2 (by decide)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Interval
