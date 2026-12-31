import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeRawMatrixMul
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootSeed
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSteps

/-!
# Normalization before the reciprocal of the matrix product kernel

`raw_matrix_mul_kernel` reduces a product below `2^100` by twice the selected
prime. Lines 911 to 941 split the product into 32-bit words, shift the prime
and the product left by one bit and build the float word whose approximate
reciprocal line 942 takes.

| lines | instructions |
| --- | --- |
| 911..917 | 32-bit words of the product |
| 918..926 | words of the prime and the shift amount |
| 927..934 | doubled prime and doubled product |
| 935..941 | shifted divisor and its float word |
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Roots (modulus)

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {pc : ℕ} {ρ : SymRegs} {C : List PInstr}

/-- The 32-bit word `k` of the doubled product. -/
def shifted (x k : ℕ) : ℕ := 2*x / 2^(32*k) % 2^32

theorem shifted_lt (x k : ℕ) : shifted x k < 2^32 := Nat.mod_lt _ (by positivity)

/-- The four words hold the doubled product. -/
theorem shifted_sum {x : ℕ} (hx : x < 2^100) :
    ((shifted x 3*2^32 + shifted x 2)*2^32 + shifted x 1)*2^32 + shifted x 0 = 2*x := by
  change ((2*x/2^96 % 2^32*2^32 + 2*x/2^64 % 2^32)*2^32 + 2*x/2^32 % 2^32)*2^32 +
    2*x/2^0 % 2^32 = 2*x
  omega

/-- The registers that lines 911 to 941 read. -/
def product (aux : Bool) (x : ℕ) : SymRegs :=
  [(41,u (modulus aux)),(61,u (x % 2^64)),(62,u (x / 2^64))]

/-- The registers that the rest of the kernel reads after line 941. -/
def normalized (aux : Bool) (x : ℕ) : SymRegs :=
  [(691,0),(703,97),(704,u (2*modulus aux)),(705,0),(706,0),(707,u (shifted x 0)),
    (708,u (shifted x 1)),(709,u (shifted x 2)),(710,u (shifted x 3)),(711,0),
    (714,u (2*modulus aux*2^32)),(718,if aux then 1071120384 else 1072693248)]

/-! ## Words -/

private theorem low {n : ℕ} (hn : n < 2^64) : low32 (u n) = u (n % 2^32) := by
  rw [low32,toNat_ofNat_lt hn]

private theorem high {n : ℕ} (hn : n < 2^64) : shrw 64 (u n) 32 = u (n / 2^32) := by
  apply UInt64.toNat_inj.mp
  rw [shrw_toNat,toNat_ofNat_lt hn,toNat_ofNat_lt (by omega)]
  change (n % 2^64) >>> 32 = n / 2^32
  rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt hn]

private theorem word₀ (x : ℕ) : low32 (u (x % 2^64)) = u (x % 2^32) := by
  rw [low (by omega)]
  congr 1
  omega

private theorem rest₀ (x : ℕ) : shrw 64 (u (x % 2^64)) 32 = u (x % 2^64 / 2^32) :=
  high (by omega)

private theorem word₁ (x : ℕ) : low32 (shrw 64 (u (x % 2^64)) 32) = u (x / 2^32 % 2^32) := by
  rw [rest₀,low (by omega)]
  congr 1
  omega

private theorem word₂ {x : ℕ} (hx : x < 2^100) : low32 (u (x / 2^64)) = u (x / 2^64 % 2^32) :=
  low (by omega)

private theorem rest₂ {x : ℕ} (hx : x < 2^100) :
    shrw 64 (u (x / 2^64)) 32 = u (x / 2^64 / 2^32) :=
  high (by omega)

private theorem word₃ {x : ℕ} (hx : x < 2^100) :
    low32 (shrw 64 (u (x / 2^64)) 32) = u (x / 2^96) := by
  rw [rest₂ hx,low (by omega)]
  congr 1
  omega

private theorem modulus_lt (a : Bool) : modulus a < 2^31 := by
  cases a <;> decide

/-- A left funnel shift by one bit. -/
private theorem funnel {l h v : ℕ} (hl : l < 2^32) (hh : h < 2^32)
    (hv : v = (2*h + l / 2^31) % 2^32) :
    (AluOp.shf false false).apply [(u l).toNat,(u h).toNat,(97 : UInt64).toNat] =
      (u v).toNat := by
  rw [toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega)]
  change (l % 2^32 + 2^32*(h % 2^32)) * 2 / 2^32 % 2^32 = v
  omega

private theorem leading (a : Bool) :
    (AluOp.clz 32).apply [(u (modulus a)).toNat] = (1 : UInt64).toNat := by
  cases a <;> decide +kernel

private theorem field (a : Bool) :
    insert64 (low32 (u (2*modulus a))) (low32 0) ((32 : UInt64).toNat % 256)
      ((32 : UInt64).toNat % 256) = u (2*modulus a*2^32) := by
  cases a <;> decide +kernel

private theorem twice (a : Bool) : low32 (u (2*modulus a)) = u (2*modulus a) := by
  cases a <;> decide +kernel

private theorem permuted (a : Bool) :
    AluOp.prmt.apply [(u (2*modulus a)).toNat,(63 : UInt64).toNat,(17185 : UInt64).toNat] =
      (if a then (1071120384 : UInt64) else 1072693248).toNat := by
  cases a <;> decide +kernel

/-! ## Steps with a register frame -/

/-- Keep the registers `B` of the front `F` together with every later
register that `F` does not write. -/
private theorem narrow {F B : SymRegs} {ok : ℕ → Bool} (h : Abs s pc (F ++ ρ))
    (live : Live F B) (cover : F.all (fun x => ok x.1 || (look B x.1).isSome) = true)
    (keep : ∀ x ∈ ρ, ok x.1 = false) : Abs s pc (B ++ ρ) :=
  h.sub fun r v hv => by
    rw [Roots.look_append] at hv ⊢
    cases hb : look B r with
    | some y =>
      rw [hb] at hv
      cases hv
      rw [live.sub _ _ hb]
      rfl
    | none =>
      rw [hb] at hv
      have held : look ρ r = some v := hv
      cases hf : look F r with
      | none => exact hv
      | some y =>
        have c := List.all_eq_true.mp cover _ (Roots.look_mem hf)
        have k := keep _ (Roots.look_mem held)
        simp [hb,k] at c

/-- Arithmetic lines from the front `L` of the registers. `B` lists every
register of `L` and every register that the lines write. -/
private theorem slice {L B : SymRegs} {n : ℕ} (h : Abs s pc (L ++ ρ))
    (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (len : ((C.drop pc).take n).length = n)
    (ok : match Roots.exec ((C.drop pc).take n) L with
      | some σ => Live σ B ∧ σ.all (fun x => (look B x.1).isSome) = true
      | none => False) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+n) (B ++ ρ) := by
  split at ok
  · rename_i σ he
    obtain ⟨z,l,hz⟩ := Roots.run (R := R) (M := M) (N := N) hc hw h (fun m hm => by
      rw [List.getElem_take,List.getElem_drop]
      exact List.getElem?_eq_getElem _) (Roots.exec_append he)
    rw [len] at hz
    exact ⟨z,l,narrow (ok := fun _ => false) hz ok.1
      (by simp only [Bool.false_or]; exact ok.2) (fun _ _ => rfl)⟩
  · exact ok.elim

/-- A one-register instruction outside the fast path of `Block.eval`. -/
private theorem alu1 {o : AluOp} {dst a : Reg} {x : UInt64} (h : Abs s pc ρ)
    (hc : (P.env t).code = C) (hi : C[pc]? = some (none,.alu o dst [.reg a]))
    (ar : 1 = o.arity) (ha : look ρ a = some x) (hu : o.unspec [x.toNat] = none) (v : UInt64)
    (he : o.apply [x.toNat] = v.toNat) :
    ∃ e, Lane P t R M N s e blank ∧ Abs e (pc+1) ((dst,v)::ρ) :=
  aluStep h hc hi ar [x.toNat] (by simp [TState.val,h.2.2 _ _ ha]) hu v he

/-- A three-register instruction outside the fast path of `Block.eval`. -/
private theorem alu3 {o : AluOp} {dst a b c : Reg} {x y z : UInt64} (h : Abs s pc ρ)
    (hc : (P.env t).code = C) (hi : C[pc]? = some (none,.alu o dst [.reg a,.reg b,.reg c]))
    (ar : 3 = o.arity) (ha : look ρ a = some x) (hb : look ρ b = some y)
    (hz : look ρ c = some z) (hu : o.unspec [x.toNat,y.toNat,z.toNat] = none) (v : UInt64)
    (he : o.apply [x.toNat,y.toNat,z.toNat] = v.toNat) :
    ∃ e, Lane P t R M N s e blank ∧ Abs e (pc+1) ((dst,v)::ρ) :=
  aluStep h hc hi ar [x.toNat,y.toNat,z.toNat]
    (by simp [TState.val,h.2.2 _ _ ha,h.2.2 _ _ hb,h.2.2 _ _ hz]) hu v he

/-! ## The lines -/

/-- The registers after line 924. -/
private def words (aux : Bool) (x : ℕ) : SymRegs :=
  [(701,96),(700,0),(699,u (modulus aux)),(698,u (modulus aux)),(697,1),(696,0),(695,0),
    (694,u (x / 2^96)),(693,u (x / 2^64 / 2^32)),(692,u (x / 2^64 % 2^32)),(691,0),
    (690,u (x / 2^32 % 2^32)),(689,u (x % 2^64 / 2^32)),(688,u (x % 2^32)),
    (41,u (modulus aux)),(61,u (x % 2^64)),(62,u (x / 2^64))]

/-- The registers after line 926. -/
private def amount (aux : Bool) (x : ℕ) : SymRegs := (703,97)::(702,1)::words aux x

/-- The registers after line 934. -/
private def doubled (aux : Bool) (x : ℕ) : SymRegs :=
  (711,0)::(710,u (shifted x 3))::(709,u (shifted x 2))::(708,u (shifted x 1))::
    (707,u (shifted x 0))::(706,0)::(705,0)::(704,u (2*modulus aux))::amount aux x

/-- The registers after line 939. -/
private def packed (aux : Bool) (x : ℕ) : SymRegs :=
  (716,63)::(715,17185)::(714,u (2*modulus aux*2^32))::(713,0)::(712,u (2*modulus aux))::
    doubled aux x

/-- The registers after line 941. -/
private def float (aux : Bool) (x : ℕ) : SymRegs :=
  (718,if aux then 1071120384 else 1072693248)::
    (717,if aux then 1071120384 else 1072693248)::packed aux x

/-- Lines 911 to 941: the doubled prime, the four words of the doubled
product and the float word of the doubled prime. The lines write registers
688 to 718 only. -/
theorem normalizeAll (hc : (P.env t).code = raw_matrix_mul_kernel.body)
    (hw : (P.env t).window = 0) (aux : Bool) {x : ℕ} (hx : x < 2^100)
    (keep : ∀ r ∈ ρ, r.1 < 688)
    (h : Abs s 911 ([(41,u (modulus aux)),(61,u (x % 2^64)),(62,u (x / 2^64))] ++ ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 942 (normalized aux x ++ (product aux x ++ ρ)) := by
  have hm := modulus_lt aux
  have h3 : x / 2^96 < 2^32 := by omega
  obtain ⟨_,r₁,h₁⟩ := slice (R := R) (M := M) (N := N) (L := product aux x)
    (B := words aux x) (n := 14) h hc hw rfl
    ⟨⟨by cases aux <;> rfl,by cases aux <;> rfl,by cases aux <;> rfl,by cases aux <;> rfl,
      by cases aux <;> rfl,by cases aux <;> rfl,by cases aux <;> rfl,
      congrArg some (word₃ hx),congrArg some (rest₂ hx),congrArg some (word₂ hx),rfl,
      congrArg some (word₁ x),congrArg some (rest₀ x),congrArg some (word₀ x),rfl,rfl,rfl,
      trivial⟩,rfl⟩
  obtain ⟨_,r₂,h₂⟩ := alu1 (R := R) (M := M) (N := N) h₁ hc (a := 699) rfl rfl rfl rfl 1
    (leading aux)
  obtain ⟨_,r₃,h₃⟩ := slice (R := R) (M := M) (N := N) (L := (702,1)::words aux x)
    (B := amount aux x) (n := 1) h₂ hc hw rfl ⟨by live,rfl⟩
  obtain ⟨_,r₄,h₄⟩ := alu3 (R := R) (M := M) (N := N) h₃ hc (a := 700) (b := 699) (c := 703)
    rfl rfl rfl rfl rfl rfl (u (2*modulus aux))
    (funnel (l := 0) (by decide) (by omega) (by omega))
  obtain ⟨_,r₅,h₅⟩ := alu3 (R := R) (M := M) (N := N) h₄ hc (a := 691) (b := 700) (c := 703)
    rfl rfl rfl rfl rfl rfl 0 rfl
  obtain ⟨_,r₆,h₆⟩ := alu3 (R := R) (M := M) (N := N) h₅ hc (a := 691) (b := 691) (c := 703)
    rfl rfl rfl rfl rfl rfl 0 rfl
  obtain ⟨_,r₇,h₇⟩ := alu3 (R := R) (M := M) (N := N) h₆ hc (a := 691) (b := 688) (c := 703)
    rfl rfl rfl rfl rfl rfl (u (shifted x 0))
    (funnel (l := 0) (by decide) (by omega) (by
      change 2*x / 2^0 % 2^32 = _
      omega))
  obtain ⟨_,r₈,h₈⟩ := alu3 (R := R) (M := M) (N := N) h₇ hc (a := 688) (b := 690) (c := 703)
    rfl rfl rfl rfl rfl rfl (u (shifted x 1))
    (funnel (by omega) (by omega) (by
      change 2*x / 2^32 % 2^32 = _
      omega))
  obtain ⟨_,r₉,h₉⟩ := alu3 (R := R) (M := M) (N := N) h₈ hc (a := 690) (b := 692) (c := 703)
    rfl rfl rfl rfl rfl rfl (u (shifted x 2))
    (funnel (by omega) (by omega) (by
      change 2*x / 2^64 % 2^32 = _
      omega))
  obtain ⟨_,r₁₀,h₁₀⟩ := alu3 (R := R) (M := M) (N := N) h₉ hc (a := 692) (b := 694) (c := 703)
    rfl rfl rfl rfl rfl rfl (u (shifted x 3))
    (funnel (by omega) h3 (by
      change 2*x / 2^96 % 2^32 = _
      omega))
  obtain ⟨_,r₁₁,h₁₁⟩ := alu3 (R := R) (M := M) (N := N) h₁₀ hc (a := 694) (b := 691) (c := 703)
    rfl rfl rfl rfl rfl rfl 0 (funnel (h := 0) (v := 0) h3 (by decide) (by omega))
  obtain ⟨_,r₁₂,h₁₂⟩ := slice (R := R) (M := M) (N := N) (L := doubled aux x)
    (B := packed aux x) (n := 5) h₁₁ hc hw rfl
    ⟨⟨rfl,rfl,congrArg some (field aux),rfl,congrArg some (twice aux),by live⟩,rfl⟩
  obtain ⟨_,r₁₃,h₁₃⟩ := alu3 (R := R) (M := M) (N := N) h₁₂ hc (a := 704) (b := 716) (c := 715)
    rfl rfl rfl rfl rfl rfl (if aux then 1071120384 else 1072693248) (permuted aux)
  obtain ⟨z,r₁₄,h₁₄⟩ := slice (R := R) (M := M) (N := N)
    (L := (717,if aux then 1071120384 else 1072693248)::packed aux x)
    (B := float aux x) (n := 1) h₁₃ hc hw rfl ⟨by live,rfl⟩
  refine ⟨z,r₁.before (r₂.before (r₃.before (r₄.before (r₅.before (r₆.before (r₇.before
    (r₈.before (r₉.before (r₁₀.before (r₁₁.before (r₁₂.before (r₁₃.before r₁₄)))))))))))),?_⟩
  rw [← List.append_assoc]
  exact narrow (ok := fun k => decide (688 ≤ k)) h₁₄ (by live) rfl
    (fun r hr => decide_eq_false (Nat.not_le.mpr (keep r hr)))

/-- `normalizeAll` without the three registers that it reads. -/
theorem normalizeOnly (hc : (P.env t).code = raw_matrix_mul_kernel.body)
    (hw : (P.env t).window = 0) (aux : Bool) {x : ℕ} (hx : x < 2^100)
    (keep : ∀ r ∈ ρ, r.1 < 61 ∧ r.1 ≠ 41)
    (h : Abs s 911 ([(41,u (modulus aux)),(61,u (x % 2^64)),(62,u (x / 2^64))] ++ ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 942 (normalized aux x ++ ρ) := by
  obtain ⟨z,lane,hz⟩ := normalizeAll (R := R) (M := M) (N := N) hc hw aux hx
    (fun r hr => by have := keep r hr; omega) h
  rw [← List.append_assoc] at hz
  exact ⟨z,lane,narrow (ok := fun k => decide (k = 41) || decide (61 ≤ k)) hz (by live) rfl
    (fun r hr => by
      have := keep r hr
      simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]
      omega)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
