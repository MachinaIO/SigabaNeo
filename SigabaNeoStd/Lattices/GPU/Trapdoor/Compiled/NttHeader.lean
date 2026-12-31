import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttBuffers
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttParams
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSteps

/-!
# The header of the two compiled transforms

Every thread first loads the scalar arguments and the fields of its limb from
the packed batch, derives the geometry of the block and tests whether it owns
a root. The forward kernel runs lines 0 to 31 and the inverse kernel lines 0
to 32. Both end with the taken branch into the first root copy, since every
lane of a block lies below the 512 roots of a tile.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Transform

/-- The registers that the rest of a transform reads after its header. -/
def header (f : Bool) (b : Ports) (p z y g : ℕ) : SymRegs :=
  if f then
    [(4,256),(6,1),(7,1024),(8,1024),(14,u b.powers.addr),(16,u b.shoup.addr),
     (19,u (262144+48*z+808)),(20,u p),(23,u y),(25,0),(29,10),(30,512),(31,1536),
     (33,1),(34,u g)]
  else
    [(4,256),(6,1),(7,1024),(8,1024),(13,u (262144+8*z+1536)),(15,u b.powers.addr),
     (17,u b.shoup.addr),(20,u (262144+48*z+808)),(21,u p),(24,u y),(26,0),(30,10),
     (31,512),(32,1536),(34,1),(35,u g)]

/-! ## Addresses inside the packed batch -/

theorem pointer_address {z : ℕ} (hz : z < 16) (k : ℕ) (hk : k = 1536 ∨ k = 1664) :
    (off (u 262144 + wide (u z) (u 8)) k).toNat = 262144+(8*z+k) := by
  rcases hk with rfl|rfl <;> interval_cases z <;> rfl

theorem modulus_address {z : ℕ} (hz : z < 16) :
    (off (u 262144 + wide (u z) (u 48)) 808).toNat = 262144+(48*z+808) := by
  interval_cases z <;> rfl

theorem modulus_pointer {z : ℕ} (hz : z < 16) :
    u 262144 + wide (u z) (u 48) + u 808 = u (262144+48*z+808) := by
  interval_cases z <;> rfl

theorem powers_pointer {z : ℕ} (hz : z < 16) :
    u 262144 + wide (u z) (u 8) + u 1536 = u (262144+8*z+1536) := by
  interval_cases z <;> rfl

theorem row_word {y : ℕ} (hy : y < 65535) : low32 (u y) + 0 = u y := by
  rw [UInt64.add_zero,low32,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem lane_below {g : ℕ} (hg : g < 256) : (u g).toNat % 2^32 < 512 := by
  rw [toNat_ofNat_lt (by omega)]
  omega

theorem field_lt {x o w v : ℕ} (h : bits x o w = v) (hw : w ≤ 64) : v < 2^64 := by
  subst h
  exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) hw)

variable {rows count packed : ℕ} {heap : List Alloc}

/-! ## The loads of one limb -/

section loads
variable {p : ℕ} {b : Ports} (f : Bool) (t : Id rows count)
  (hz : limb t.1 < 16) (args : Fields f packed (limb t.1) p b)
include hz args

theorem powers_load :
    Load ((machine rows count packed heap f).env t) Sum.argsOnly
      (machine rows count packed heap f).init (.sp .param) 8
      (off (u 262144 + wide (u (limb t.1)) (u 8)) 1536).toNat (u b.powers.addr).toNat := by
  rw [pointer_address hz 1536 (.inl rfl),toNat_ofNat_lt (field_lt args.powers (by decide))]
  exact packed_load_args f t (.inr rfl) (by omega) (by omega) args.powers

theorem shoup_load :
    Load ((machine rows count packed heap f).env t) Sum.argsOnly
      (machine rows count packed heap f).init (.sp .param) 8
      (off (u 262144 + wide (u (limb t.1)) (u 8)) 1664).toNat (u b.shoup.addr).toNat := by
  rw [pointer_address hz 1664 (.inr rfl),toNat_ofNat_lt (field_lt args.shoup (by decide))]
  exact packed_load_args f t (.inr rfl) (by omega) (by omega) args.shoup

theorem modulus_load :
    Load ((machine rows count packed heap f).env t) Sum.argsOnly
      (machine rows count packed heap f).init (.sp .param) 4
      (off (u 262144 + wide (u (limb t.1)) (u 48)) 808).toNat (u p).toNat := by
  rw [modulus_address hz,toNat_ofNat_lt (field_lt args.modulus (by decide))]
  exact packed_load_args f t (.inl rfl) (by omega) (by omega) args.modulus

end loads

/-! ## The two headers -/

theorem forward_run (h : (launch rows count packed heap).Admits (kernel true))
    (t : Id rows count) (hz : limb t.1 < 16) {p : ℕ} {b : Ports}
    (args : Fields true packed (limb t.1) p b) {N : Mem} :
    let P := machine rows count packed heap true
    ∃ z, Lane P t Sum.argsOnly P.init N (P.env t).start z blank ∧
      Abs z 33 (header true b p (limb t.1) (poly t.1) t.2.val) := by
  intro P
  have hy : poly t.1 < 65535 := (poly_lt t.1).trans_le h.1.2.1
  have hc : (P.env t).code = ntt_forward_kernel.body := rfl
  have hw : (P.env t).window = 0 := (device rows count packed heap true).window t
  obtain ⟨a,la,ha⟩ := straight (P := P) (t := t) (R := Sum.argsOnly) (M := P.init) (N := N)
    (first h t) hc hw 22
    [1,1024,1024,0,u b.powers.addr,u b.shoup.addr,u p]
    [(3,u t.2.val),(4,256),(6,1),(7,1024),(8,1024),(14,u b.powers.addr),(16,u b.shoup.addr),
     (19,u (262144+48*limb t.1+808)),(20,u p),(23,u (poly t.1)),(25,0),(26,2097152)] rfl
    ⟨stride_load_args true t,size_load_args true t,span_load_args true t,
     origin_load_args true t,powers_load true t hz args,shoup_load true t hz args,
     modulus_load true t hz args,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
     congrArg some (modulus_pointer hz),rfl,congrArg some (row_word hy),rfl,rfl,trivial⟩
  obtain ⟨c,lc,hc'⟩ := aluStep (P := P) (t := t) (R := Sum.argsOnly) (M := P.init) (N := N)
    (o := .bfind 32 false true) (dst := 27) (args := [.reg 26]) ha hc rfl rfl [2097152]
    (by simp [TState.val,ha.2.2 26 2097152 rfl]) rfl 10 rfl
  obtain ⟨d,ld,hd⟩ := straight (P := P) (t := t) (R := Sum.argsOnly) (M := P.init) (N := N)
    hc' hc hw 1 []
    [(3,u t.2.val),(4,256),(6,1),(7,1024),(8,1024),(14,u b.powers.addr),(16,u b.shoup.addr),
     (19,u (262144+48*limb t.1+808)),(20,u p),(23,u (poly t.1)),(25,0),(27,10),(28,2097152)] rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨e,le,he⟩ := aluStep (P := P) (t := t) (R := Sum.argsOnly) (M := P.init) (N := N)
    (o := .bfind 32 false true) (dst := 29) (args := [.reg 28]) hd hc rfl rfl [2097152]
    (by simp [TState.val,hd.2.2 28 2097152 rfl]) rfl 10 rfl
  obtain ⟨g,lg,hg⟩ := straight (P := P) (t := t) (R := Sum.argsOnly) (M := P.init) (N := N)
    he hc hw 6 []
    ((35,1)::header true b p (limb t.1) (poly t.1) t.2.val) rfl
    ⟨congrArg some (ite_eq_left (lane_below t.2.isLt)),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
     rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨z,lz,hz'⟩ := taken (P := P) (t := t) (R := Sum.argsOnly) (M := P.init) (N := N)
    (dest := 33) (p := 35) (v := 1) hg hc rfl rfl (by decide)
  exact ⟨z,la.before (lc.before (ld.before (le.before (lg.before lz)))),
    hz'.sub (Live.sub (ρ := (35,1)::header true b p (limb t.1) (poly t.1) t.2.val)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)⟩

theorem inverse_run (h : (launch rows count packed heap).Admits (kernel false))
    (t : Id rows count) (hz : limb t.1 < 16) {p : ℕ} {b : Ports}
    (args : Fields false packed (limb t.1) p b) {N : Mem} :
    let P := machine rows count packed heap false
    ∃ z, Lane P t Sum.argsOnly P.init N (P.env t).start z blank ∧
      Abs z 34 (header false b p (limb t.1) (poly t.1) t.2.val) := by
  intro P
  have hy : poly t.1 < 65535 := (poly_lt t.1).trans_le h.1.2.1
  have hc : (P.env t).code = ntt_inverse_kernel.body := rfl
  have hw : (P.env t).window = 0 := (device rows count packed heap false).window t
  obtain ⟨a,la,ha⟩ := straight (P := P) (t := t) (R := Sum.argsOnly) (M := P.init) (N := N)
    (first h t) hc hw 23
    [1,1024,1024,0,u b.powers.addr,u b.shoup.addr,u p]
    [(3,u t.2.val),(4,256),(6,1),(7,1024),(8,1024),(13,u (262144+8*limb t.1+1536)),
     (15,u b.powers.addr),(17,u b.shoup.addr),(20,u (262144+48*limb t.1+808)),(21,u p),
     (24,u (poly t.1)),(26,0),(27,2097152)] rfl
    ⟨stride_load_args false t,size_load_args false t,span_load_args false t,
     origin_load_args false t,powers_load false t hz args,shoup_load false t hz args,
     modulus_load false t hz args,rfl,rfl,rfl,rfl,rfl,congrArg some (powers_pointer hz),rfl,rfl,
     congrArg some (modulus_pointer hz),rfl,congrArg some (row_word hy),rfl,rfl,trivial⟩
  obtain ⟨c,lc,hc'⟩ := aluStep (P := P) (t := t) (R := Sum.argsOnly) (M := P.init) (N := N)
    (o := .bfind 32 false true) (dst := 28) (args := [.reg 27]) ha hc rfl rfl [2097152]
    (by simp [TState.val,ha.2.2 27 2097152 rfl]) rfl 10 rfl
  obtain ⟨d,ld,hd⟩ := straight (P := P) (t := t) (R := Sum.argsOnly) (M := P.init) (N := N)
    hc' hc hw 1 []
    [(3,u t.2.val),(4,256),(6,1),(7,1024),(8,1024),(13,u (262144+8*limb t.1+1536)),
     (15,u b.powers.addr),(17,u b.shoup.addr),(20,u (262144+48*limb t.1+808)),(21,u p),
     (24,u (poly t.1)),(26,0),(28,10),(29,2097152)] rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨e,le,he⟩ := aluStep (P := P) (t := t) (R := Sum.argsOnly) (M := P.init) (N := N)
    (o := .bfind 32 false true) (dst := 30) (args := [.reg 29]) hd hc rfl rfl [2097152]
    (by simp [TState.val,hd.2.2 29 2097152 rfl]) rfl 10 rfl
  obtain ⟨g,lg,hg⟩ := straight (P := P) (t := t) (R := Sum.argsOnly) (M := P.init) (N := N)
    he hc hw 6 []
    ((36,1)::header false b p (limb t.1) (poly t.1) t.2.val) rfl
    ⟨congrArg some (ite_eq_left (lane_below t.2.isLt)),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
     rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨z,lz,hz'⟩ := taken (P := P) (t := t) (R := Sum.argsOnly) (M := P.init) (N := N)
    (dest := 34) (p := 36) (v := 1) hg hc rfl rfl (by decide)
  exact ⟨z,la.before (lc.before (ld.before (le.before (lg.before lz)))),
    hz'.sub (Live.sub (ρ := (36,1)::header false b p (limb t.1) (poly t.1) t.2.val)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)⟩

/-- From the launch to the first root copy of either transform. -/
theorem header_run {f : Bool} (h : (launch rows count packed heap).Admits (kernel f))
    (t : Id rows count) (hz : limb t.1 < 16) {p : ℕ} {b : Ports}
    (args : Fields f packed (limb t.1) p b) {N : Mem} :
    let P := machine rows count packed heap f
    ∃ z, Lane P t Sum.argsOnly P.init N (P.env t).start z blank ∧
      Abs z (if f then 33 else 34) (header f b p (limb t.1) (poly t.1) t.2.val) := by
  cases f
  · exact inverse_run h t hz args
  · exact forward_run h t hz args

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
