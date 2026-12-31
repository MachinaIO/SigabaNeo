import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootSeedRun

/-!
# Step rules for the two ends of the matrix residue

The reduction of a 128-bit accumulator in `raw_matrix_mul_kernel` enters through a
dispatch on the high word and leaves through a funnel shift of the normalised
remainder. This file collects the generic rules those two ends need: arithmetic
runs under a register frame, single instructions outside the fast evaluator, the
funnel shift, and the bit facts of the narrow path.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {C : List PInstr} {pc : ℕ} {ρ A B D σ : SymRegs}

/-- Lines `pc` to `pc+n-1` of `C` on an accepted arithmetic run from the registers `A`,
under any further registers `ρ`. -/
theorem steps (h : Abs s pc (A ++ ρ)) (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (n : ℕ) (σ : SymRegs) (len : ((C.drop pc).take n).length = n)
    (he : Roots.exec ((C.drop pc).take n) A = some σ) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+n) (σ ++ ρ) := by
  obtain ⟨z,lane,hz⟩ := Roots.run (R := R) (M := M) (N := N) hc hw h (fun j hj => by
    rw [List.getElem_take, List.getElem_drop]
    exact List.getElem?_eq_getElem _) (Roots.exec_append he)
  rw [len] at hz
  exact ⟨z,lane,hz⟩

/-- One arithmetic instruction from the PTX transition itself, for operations and
operands outside the fast evaluator. -/
theorem opStep {o : AluOp} {dst : Reg} {as : List (Src Reg)}
    (h : Abs s pc (A ++ ρ)) (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (hi : C[pc]? = some (none,.alu o dst as)) (xs : List UInt64)
    (hs : sources (A ++ ρ) as = some xs) (ha : as.length = o.arity)
    (hu : o.unspec (xs.map UInt64.toNat) = none)
    (v : UInt64) (he : o.apply (xs.map UInt64.toNat) = v.toNat) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) (((dst,v)::A) ++ ρ) :=
  aluStep h hc hi ha _ (sources_ok h hw hs).1 hu v he

/-- `shf.r.wrap.b32`: the 64 bits `b:a` shifted right by `c` modulo 32. -/
def funnel (a b c : UInt64) : UInt64 :=
  u (cat 32 b.toNat a.toNat / 2^(c.toNat % 32) % 2^32)

theorem shfStep {dst a b c : Reg} {x y n : UInt64}
    (h : Abs s pc (A ++ ρ)) (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (hi : C[pc]? = some (none,.alu (.shf true false) dst [.reg a,.reg b,.reg c]))
    (hs : sources (A ++ ρ) [.reg a,.reg b,.reg c] = some [x,y,n]) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) (((dst,funnel x y n)::A) ++ ρ) := by
  refine opStep h hc hw hi [x,y,n] hs rfl rfl _ ?_
  rw [funnel, toNat_ofNat_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  rfl

theorem funnel_zero : funnel 0 0 97 = 0 := rfl

/-- Shifting a doubled word by 97, that is by one, halves it. -/
theorem funnel_half {r : ℕ} (hr : r < 2^31) : funnel (u (2*r)) 0 97 = u r := by
  have e : (u (2*r)).toNat = 2*r := toNat_ofNat_lt (by omega)
  unfold funnel cat
  rw [e]
  congr 1
  change (2*r % 2^32 + 2^32 * (0 % 2^32)) / 2 % 2^32 = r
  omega

/-- Inserting a zero high half keeps a 32-bit word. -/
theorem field {r : ℕ} (hr : r < 2^32) : insert64 0 (u r) 32 32 = u r := by
  have e : (u r).toNat = r := toNat_ofNat_lt (by omega)
  show UInt64.ofNat (joinBits 32 (0 : UInt64).toNat (u r).toNat % 2^64) = u r
  rw [e, joinBits]
  congr 1
  show (2^32 * 0 + r % 2^32) % 2^64 = r
  omega

/-- The mask of the upper 32 bits vanishes exactly on 32-bit values. -/
theorem high_clear {n : ℕ} (hn : n < 2^64) :
    n &&& 18446744069414584320 = 0 ↔ n < 2^32 := by
  have split : n = (n &&& 18446744069414584320) ||| n % 2^32 := by
    have e : n &&& (18446744069414584320 ||| (2^32-1)) = n := by
      rw [show (18446744069414584320 ||| (2^32-1) : ℕ) = 2^64-1 from by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hn]
    rw [Nat.and_or_distrib_left, Nat.and_two_pow_sub_one_eq_mod] at e
    exact e.symm
  constructor
  · intro h
    rw [h, Nat.zero_or] at split
    omega
  · intro h
    have z : (n &&& 18446744069414584320) &&& (2^32-1) = 0 := by
      rw [Nat.and_assoc, show (18446744069414584320 &&& (2^32-1) : ℕ) = 0 from by decide,
        Nat.and_zero]
    have le : n &&& 18446744069414584320 ≤ n := Nat.and_le_left
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)] at z
    exact z

/-- The compiled test that both operands of the narrow remainder fit in 32 bits. -/
theorem wide_flag {x p : ℕ} (hx : x < 2^64) (hp : p < 2^32) :
    (u x ||| u p) &&& u 18446744069414584320 = 0 ↔ x < 2^32 := by
  have hp' : p < 2^64 := hp.trans (by decide)
  have e : ((u x ||| u p) &&& u 18446744069414584320).toNat =
      (x ||| p) &&& 18446744069414584320 := by
    rw [UInt64.toNat_and, UInt64.toNat_or, toNat_ofNat_lt hx, toNat_ofNat_lt hp',
      toNat_ofNat_lt (by decide)]
  have b : x ||| p < 2^64 := Nat.or_lt_two_pow hx hp'
  constructor
  · intro h
    have z : (x ||| p) &&& 18446744069414584320 = 0 := by
      rw [← e, h]
      rfl
    exact lt_of_le_of_lt Nat.left_le_or ((high_clear b).mp z)
  · intro h
    apply UInt64.toNat_inj.mp
    rw [e]
    exact (high_clear b).mpr (Nat.or_lt_two_pow h hp)

/-- Narrow a register list under a frame of registers below 60. Every register the
longer list holds is either a temporary from 60 upwards or kept by the shorter list. -/
theorem reframe (live : Live σ B)
    (ok : σ.all (fun x => decide (60 ≤ x.1) || (look B x.1).isSome) = true)
    (keep : ∀ r ∈ ρ, r.1 < 60) :
    ∀ r v, look (B ++ ρ) r = some v → look (σ ++ ρ) r = some v := by
  intro r v hv
  rw [Roots.look_append] at hv ⊢
  cases ho : look B r with
  | some x =>
    rw [ho] at hv
    cases hv
    rw [live.sub _ _ ho]
    rfl
  | none =>
    rw [ho] at hv
    have hv' : look ρ r = some v := hv
    cases hw : look σ r with
    | none => exact hv
    | some y =>
      have e : (decide (60 ≤ r) || (look B r).isSome) = true :=
        List.all_eq_true.mp ok _ (Roots.look_mem hw)
      have lt : r < 60 := keep _ (Roots.look_mem hv')
      rw [ho] at e
      simp only [Option.isSome_none, Bool.or_false, decide_eq_true_eq] at e
      omega

/-- Drop the registers `B` from the middle of a list when the frame agrees with them. -/
theorem forget (agree : ∀ r w, look B r = some w → ∀ v, look ρ r = some v → v = w) :
    ∀ r v, look (D ++ ρ) r = some v → look (D ++ (B ++ ρ)) r = some v := by
  intro r v hv
  rw [Roots.look_append] at hv ⊢
  rw [Roots.look_append]
  cases hd : look D r with
  | some x =>
    rw [hd] at hv
    exact hv
  | none =>
    rw [hd] at hv
    have hv' : look ρ r = some v := hv
    cases hb : look B r with
    | none => exact hv
    | some w =>
      rw [agree r w hb v hv']
      rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
