import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetIntervalCode

/-!
# Instructions 2745 to 2758 of gadget_kernel

The block converts the distance in registers 2451 and 2450 as a two-word integer, downward
and upward, scales both conversions by `2^-4`, squares them outward and multiplies the
squares by the reciprocal pair in registers 2398 and 2392. It leaves the endpoint words
`ends d a b` in registers 2463 and 2465, which are
`Double.PTX.inputsOf (Argument.gadget d a b 16)`. A digit uses the
factors in registers 2256 and 2260.

The four operands are read from any register list that holds them. The block writes
registers 2452 to 2465 only, so the whole list is kept below the two endpoint words.
Control leaves the block at instruction 2759, the first instruction of the filter.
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

/-- Registers on arrival at instruction 2759: the lower endpoint word in register
2463 and the upper one in register 2465, above the registers of the entry. -/
def digitEnds (d a b : ℕ) (ρ : SymRegs) : SymRegs :=
  (2463,u (ends d a b).1)::(2465,u (ends d a b).2)::ρ

/-- The arrival registers keep every register of the entry. -/
theorem digitEnds_keep {z : Thread} {pc : ℕ} (h : Abs z pc (digitEnds d a b ρ))
    (hρ : ∀ x ∈ ρ, x.1 < 2452 ∨ 2465 < x.1) : Abs z pc ρ := by
  refine h.sub fun r v k => ?_
  obtain ⟨x,hx,rfl⟩ := look_mem k
  have o := hρ x hx
  have n₁ : Nat.beq 2463 x.1 = false := by
    cases e : Nat.beq 2463 x.1
    · rfl
    · have := Nat.eq_of_beq_eq_true e
      omega
  have n₂ : Nat.beq 2465 x.1 = false := by
    cases e : Nat.beq 2465 x.1
    · rfl
    · have := Nat.eq_of_beq_eq_true e
      omega
  rw [digitEnds,look,n₁,look,n₂]
  exact k

/-- Instructions 2745 to 2758 leave the endpoint words of the distance `d` and the
factors `a` and `b` in registers 2463 and 2465. -/
theorem digit (hc : (P.env t).code = C) (K : DigitCode C) (hw : (P.env t).window = 0)
    (hd : d < 2^128) (ha : 0 < a ∧ a < 2^64) (hb : 0 < b ∧ b < 2^64)
    (hρ : ∀ x ∈ ρ, x.1 < 2452 ∨ 2465 < x.1)
    (high : look ρ 2451 = some (u (d / 2^64))) (low : look ρ 2450 = some (u (d % 2^64)))
    (lower : look ρ 2398 = some (u (pair a b).1))
    (upper : look ρ 2392 = some (u (pair a b).2)) (hs : Abs s 2745 ρ) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 2759 (digitEnds d a b ρ) := by
  have hh : d / 2^64 < 2^64 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hd
  have hl : d % 2^64 < 2^64 := Nat.mod_lt _ (by positivity)
  have w := words hd ha hb
  have live : Live ρ [(2451,u (d / 2^64)),(2450,u (d % 2^64)),(2398,u (pair a b).1),
      (2392,u (pair a b).2)] := ⟨high,low,lower,upper,trivial⟩
  have r : Reach P t R M N s 2745 _ := ⟨s,Lane.nil s,focus hs live⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 2452) (ws := [d / 2^64])
    (v := fromWord .rm (d / 2^64)) (K.get rfl) rfl ⟨hh,trivial⟩ rfl w.high.down rfl
    w.high.downLt
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rn) (dst := 2453)
    (ws := [fromWord .rm (d / 2^64),scale64]) (v := top .rm d) w.topDown rfl
    (K.get rfl) rfl ⟨w.high.downLt,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 2454) (ws := [d % 2^64])
    (v := fromWord .rm (d % 2^64)) (K.get rfl) rfl ⟨hl,trivial⟩ rfl w.low.down rfl
    w.low.downLt
  have r := r.next fun _ hy => flt hy hc hw (o := .add) (m := .rm) (dst := 2455)
    (ws := [top .rm d,fromWord .rm (d % 2^64)]) (v := whole .rm d) w.wholeDown rfl
    (K.get rfl) rfl ⟨top_lt _ _,w.low.downLt,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rn) (dst := 2456)
    (ws := [whole .rm d,scale4]) (v := scaled .rm d) w.scaledDown rfl
    (K.get rfl) rfl ⟨whole_lt _ _,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 2457) (ws := [d / 2^64])
    (v := fromWord .rp (d / 2^64)) (K.get rfl) rfl ⟨hh,trivial⟩ rfl w.high.up rfl
    w.high.upLt
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rn) (dst := 2458)
    (ws := [fromWord .rp (d / 2^64),scale64]) (v := top .rp d) w.topUp rfl
    (K.get rfl) rfl ⟨w.high.upLt,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 2459) (ws := [d % 2^64])
    (v := fromWord .rp (d % 2^64)) (K.get rfl) rfl ⟨hl,trivial⟩ rfl w.low.up rfl
    w.low.upLt
  have r := r.next fun _ hy => flt hy hc hw (o := .add) (m := .rp) (dst := 2460)
    (ws := [top .rp d,fromWord .rp (d % 2^64)]) (v := whole .rp d) w.wholeUp rfl
    (K.get rfl) rfl ⟨top_lt _ _,w.low.upLt,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rn) (dst := 2461)
    (ws := [whole .rp d,scale4]) (v := scaled .rp d) w.scaledUp rfl
    (K.get rfl) rfl ⟨whole_lt _ _,by decide,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 2462)
    (ws := [scaled .rm d,scaled .rm d]) (v := (squares d).1) w.squareDown (squares_fst d)
    (K.get rfl) rfl ⟨scaled_lt _ _,scaled_lt _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 2463)
    (ws := [(squares d).1,(pair a b).1]) (v := (ends d a b).1) w.lower (ends_fst d a b)
    (K.get rfl) rfl ⟨(squares_lt d).1,(pair_lt a b).1,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 2464)
    (ws := [scaled .rp d,scaled .rp d]) (v := (squares d).2) w.squareUp (squares_snd d)
    (K.get rfl) rfl ⟨scaled_lt _ _,scaled_lt _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 2465)
    (ws := [(squares d).2,(pair a b).2]) (v := (ends d a b).2) w.upper (ends_snd d a b)
    (K.get rfl) rfl ⟨(squares_lt d).2,(pair_lt a b).2,trivial⟩ rfl
  obtain ⟨z,k,hz⟩ := r
  have far : ∀ r ∈ ([2451,2450,2398,2392] : List ℕ), r < 2452 ∨ 2465 < r := by decide
  exact ⟨z,k,settle (trim (lo := 2452) (hi := 2465) hz
    [(2463,u (ends d a b).1),(2465,u (ends d a b).2)] ⟨rfl,rfl,trivial⟩
    (by reciprocal_keep) (outer (ins := [(2451,u (d / 2^64)),(2450,u (d % 2^64)),
      (2398,u (pair a b).1),(2392,u (pair a b).2)]) hρ far)) live⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Interval
