import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttViews

/-!
# The coordinates of a thread inside the source view

After the root copies every thread splits its row into the quotient and the
remainder by the row stride of the view and derives the address of its first
coefficient. The forward kernel runs lines 66 to 91 and the inverse kernel
lines 67 to 92. The row and the stride fit in 32 bits, so both kernels take
the branch into the 32-bit division.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Transform

/-- The registers that the first loads read after the coordinates. -/
def coordinatesRegs (f : Bool) (b : Ports) (p z y g : ℕ) : SymRegs :=
  (if f then [(64,256),(68,u y),(73,0),(75,u g),(85,cellAddr b.src y g),(86,4)]
   else [(65,256),(69,u y),(74,0),(76,u g),(86,cellAddr b.src y g),(87,4)]) ++
    header f b p z y g

namespace Coordinates

/-! ## Arithmetic of the quotient and the remainder -/

private theorem low_u {n : ℕ} (hn : n < 2^32) : low32 (u n) = u n := by
  rw [low32,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt hn]

/-- The row has no bit above the low word, so the 32-bit division is used. -/
private theorem small {y : ℕ} (hy : y < 65535) :
    (if (u y ||| 1) &&& UInt64.ofNat 18446744069414584320 = UInt64.ofNat 0
      then (1 : UInt64) else 0) = 1 := by
  refine ite_eq_left (UInt64.toNat_inj.mp ?_)
  have hx : y ||| 1 < 2^32 := Nat.or_lt_two_pow (by omega) (by decide)
  have hl : (y ||| 1) &&& 18446744069414584320 ≤ y ||| 1 := Nat.and_le_left
  have hm := Nat.and_mod_two_pow (a := y ||| 1) (b := 18446744069414584320) (n := 32)
  rw [show 18446744069414584320 % 2^32 = 0 by decide,Nat.and_zero,
    Nat.mod_eq_of_lt (by omega)] at hm
  rw [UInt64.toNat_and,UInt64.toNat_or,toNat_ofNat_lt (by omega)]
  exact hm

private theorem quotient {y : ℕ} (hy : y < 65535) :
    low32 (low32 (low32 (u y)) / low32 (low32 1)) = u y := by
  rw [low_u (by omega),low_u (by omega),show low32 (low32 1) = 1 by decide,
    UInt64.div_one,low_u (by omega)]

private theorem lane {g : ℕ} (hg : g < 256) : low32 (low32 (u g + 0)) = u g := by
  rw [UInt64.add_zero,low_u (by omega),low_u (by omega)]

private theorem cell (v : Buffer) {y g : ℕ} (hg : g < 256) :
    u 4096 * u y + u v.addr + u 4096 * (u y - u y * 1) + u 4 * low32 (low32 (u g + 0)) =
      cellAddr v y g := by
  rw [cellAddr,cellPtr,lane hg,UInt64.mul_one,UInt64.sub_self]

variable {rows count packed p : ℕ} {heap : List Alloc} {b : Ports}
  {tab : Transform.Table p} {x : ℕ → ZMod p} {N : Mem}

private theorem forward (t : Id rows count) (h : Input packed heap true t.1 b tab x) :
    let P := machine rows count packed heap true
    ∀ a, Abs a 66 (header true b p (limb t.1) (poly t.1) t.2.val) →
      ∃ z, Lane P t (source b true (poly t.1)) P.init N a z blank ∧
        Abs z 92 (coordinatesRegs true b p (limb t.1) (poly t.1) t.2.val) := by
  intro P a ha
  have hy : poly t.1 < 65535 := (poly_lt t.1).trans_le h.admit.1.2.1
  have hc : (P.env t).code = ntt_forward_kernel.body := rfl
  have hw : (P.env t).window = 0 := (device rows count packed heap true).window t
  have v := h.src t
  obtain ⟨c,lc,hc'⟩ := straight (P := P) (t := t) (R := source b true (poly t.1))
    (M := P.init) (N := N) ha hc hw 4 []
    ((67,1)::(64,256)::header true b p (limb t.1) (poly t.1) t.2.val) rfl
    ⟨congrArg some (small hy),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
     trivial⟩
  obtain ⟨d,ld,hd⟩ := taken (P := P) (t := t) (R := source b true (poly t.1))
    (M := P.init) (N := N) (dest := 73) (p := 67) (v := 1) hc' hc rfl rfl (by decide)
  obtain ⟨e,le,he⟩ := straight (P := P) (t := t) (R := source b true (poly t.1))
    (M := P.init) (N := N) hd hc hw 4 []
    ((64,256)::(68,u (poly t.1))::header true b p (limb t.1) (poly t.1) t.2.val) rfl
    ⟨rfl,congrArg some (quotient hy),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
     rfl,trivial⟩
  obtain ⟨z,lz,hz⟩ := straight (P := P) (t := t) (R := source b true (poly t.1))
    (M := P.init) (N := N) he hc hw 15 [u 4096,u b.src.addr,u 4096,u 4,u 4]
    (coordinatesRegs true b p (limb t.1) (poly t.1) t.2.val) rfl
    ⟨v.rowStep,v.pointer,v.colStep,v.stride,v.width,rfl,rfl,
     congrArg some (UInt64.mul_one _ ▸ UInt64.sub_self _),congrArg some (lane t.2.isLt),
     congrArg some (cell b.src t.2.isLt),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
     rfl,rfl,rfl,trivial⟩
  exact ⟨z,lc.before (ld.before (le.before lz)),hz⟩

private theorem inverse (t : Id rows count) (h : Input packed heap false t.1 b tab x) :
    let P := machine rows count packed heap false
    ∀ a, Abs a 67 (header false b p (limb t.1) (poly t.1) t.2.val) →
      ∃ z, Lane P t (source b false (poly t.1)) P.init N a z blank ∧
        Abs z 93 (coordinatesRegs false b p (limb t.1) (poly t.1) t.2.val) := by
  intro P a ha
  have hy : poly t.1 < 65535 := (poly_lt t.1).trans_le h.admit.1.2.1
  have hc : (P.env t).code = ntt_inverse_kernel.body := rfl
  have hw : (P.env t).window = 0 := (device rows count packed heap false).window t
  have v := h.src t
  obtain ⟨c,lc,hc'⟩ := straight (P := P) (t := t) (R := source b false (poly t.1))
    (M := P.init) (N := N) ha hc hw 4 []
    ((68,1)::(65,256)::header false b p (limb t.1) (poly t.1) t.2.val) rfl
    ⟨congrArg some (small hy),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
     rfl,trivial⟩
  obtain ⟨d,ld,hd⟩ := taken (P := P) (t := t) (R := source b false (poly t.1))
    (M := P.init) (N := N) (dest := 74) (p := 68) (v := 1) hc' hc rfl rfl (by decide)
  obtain ⟨e,le,he⟩ := straight (P := P) (t := t) (R := source b false (poly t.1))
    (M := P.init) (N := N) hd hc hw 4 []
    ((65,256)::(69,u (poly t.1))::header false b p (limb t.1) (poly t.1) t.2.val) rfl
    ⟨rfl,congrArg some (quotient hy),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
     rfl,rfl,trivial⟩
  obtain ⟨z,lz,hz⟩ := straight (P := P) (t := t) (R := source b false (poly t.1))
    (M := P.init) (N := N) he hc hw 15 [u 4096,u b.src.addr,u 4096,u 4,u 4]
    (coordinatesRegs false b p (limb t.1) (poly t.1) t.2.val) rfl
    ⟨v.rowStep,v.pointer,v.colStep,v.stride,v.width,rfl,rfl,
     congrArg some (UInt64.mul_one _ ▸ UInt64.sub_self _),congrArg some (lane t.2.isLt),
     congrArg some (cell b.src t.2.isLt),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
     rfl,rfl,rfl,rfl,trivial⟩
  exact ⟨z,lc.before (ld.before (le.before lz)),hz⟩

end Coordinates

/-- From the last root copy to the first load of a coefficient: the row
splits into the quotient and the zero remainder by the row stride. -/
theorem coordinates_run {rows count packed p : ℕ} [Fact p.Prime] {heap : List Alloc}
    {f : Bool} {b : Ports} {tab : Transform.Table p} {x : ℕ → ZMod p} {N : Mem}
    (t : Id rows count) (h : Input packed heap f t.1 b tab x) :
    let P := machine rows count packed heap f
    ∀ a, Abs a (if f then 66 else 67) (header f b p (limb t.1) (poly t.1) t.2.val) →
      ∃ z, Lane P t (source b f (poly t.1)) P.init N a z blank ∧
        Abs z (if f then 92 else 93)
          (coordinatesRegs f b p (limb t.1) (poly t.1) t.2.val) := by
  cases f
  · exact Coordinates.inverse t h
  · exact Coordinates.forward t h

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
