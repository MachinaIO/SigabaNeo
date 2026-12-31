import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillQuickRun
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionConvertWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Normal

/-!
# Instructions 1014 to 1121 of decision_refill_kernel

Registers 795 and 802 hold words 7 and 6 of the lower bound. Register 782 holds word 7
of the upper bound and the low half of register 778 holds its word 6. Register 830 holds
the first word of the comparison coin. Instructions 1014 to 1026 convert the two prefixes
to the endpoints of `Double.PTX.endpoints` and keep the leading 26 bits of the coin word.
The binary64 filter then leaves the outcome of `Double.PTX.quick` in register 846:
0 to reject, 1 to accept and 2 to request the exact comparison. Instructions 1117 to 1121
continue at 1122 when the comparison is open and the round is not zero, and at 4066
otherwise. Every register below 832 is kept.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Quick
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec Lachesis.Float
open SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (Reach op convertOp convertMul
  convertScale convertDown convertUp convertKeep convertInsert convertSucc convertPrefix_lt)
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP (code step zeroTest)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

variable {σ : Shape} {radix width : ℕ} {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {ρ τ : SymRegs} {L U c k : ℕ} {a : UInt64}

/-- The registers that instructions 1014 to 1116 read, above the registers they keep. -/
def words (σ : Shape) (L U : ℕ) (a : UInt64) (c : ℕ) (ρ : SymRegs) : SymRegs :=
  (σ.reg 795,u (Fixed.word L 7))::(σ.reg 802,u (Fixed.word L 6))::(σ.reg 782,u
      (Fixed.word U 7))::(σ.reg 778,a)::
    (σ.reg 830,u c)::ρ

/-- Registers on arrival at instruction 1117: the filter outcome σ above the inputs. -/
def decided (σ : Shape) (L U : ℕ) (a : UInt64) (c : ℕ) (q : PrefixBits) (ρ : SymRegs) : SymRegs :=
  (σ.reg 846,u (code (Double.PTX.quick ⟨L,U⟩ q)))::words σ L U a c ρ

theorem words_low (hρ : ∀ b ∈ ρ, b.1 < (σ.reg 832)) : ∀ b ∈ words σ L U a c ρ, b.1 < (σ.reg 832) :=
    by
  intro b hb
  simp only [words,List.mem_cons] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | hb
  · cases σ <;> simp [Shape.reg]
  · cases σ <;> simp [Shape.reg]
  · cases σ <;> simp [Shape.reg]
  · cases σ <;> simp [Shape.reg]
  · cases σ <;> simp [Shape.reg]
  · exact hρ b hb

/-- A pair already held may be repeated in front of the kept registers. -/
theorem Keep.push {r : ℕ} {v : UInt64} (h : Keep σ τ ρ) (hr : look τ r = some v) :
    Keep σ τ ((r,v)::ρ) := by
  intro r' v' lt k
  unfold look at k
  cases e : Nat.beq r r' <;> rw [e] at k
  · exact h r' v' lt k
  · obtain rfl := Nat.eq_of_beq_eq_true e
    cases k
    exact hr

/-- Drop a repeated pair below the head. -/
theorem drop {pc b : ℕ} {y : Thread} {x : ℕ × UInt64} {w : UInt64}
    (h : Abs y pc (x::(b,w)::ρ)) (hb : look ρ b = some w) : Abs y pc (x::ρ) := by
  obtain ⟨d,x⟩ := x
  refine h.sub fun r v k => ?_
  unfold look at k ⊢
  cases e : Nat.beq d r <;> rw [e] at k
  · change look ((b,w)::ρ) r = some v
    change look ρ r = some v at k
    unfold look
    cases e' : Nat.beq b r
    · exact k
    · obtain rfl := Nat.eq_of_beq_eq_true e'
      rw [hb] at k
      exact k
  · exact k

/-- Instruction 1020 extracts word 6 of the upper bound from register 778. -/
theorem mask {w : ℕ} (hw : w < 2^32) (ha : a.toNat % 2^32 = w) :
    (AluOp.and 64).apply [a.toNat,(u 4294967295).toNat] = (u w).toNat := by
  rw [toNat_ofNat_lt (hw.trans (by decide))]
  change (a.toNat &&& 4294967295) % 2^64 = w
  rw [show (4294967295:ℕ) = 2^32 - 1 by rfl,Nat.and_two_pow_sub_one_eq_mod,ha]
  exact Nat.mod_eq_of_lt (hw.trans (by decide))

/-- The two endpoint words σ read the two arguments of the filter exactly. -/
theorem pair (b : Decision.Bounds) (l : b.lo / 2^192 < 2^64) (h : b.hi / 2^192 + 1 < 2^64) :
    Double.PTX.Pair (Double.PTX.endpoints b) ((Decision.data b).lo,(Decision.data b).hi) :=
  ⟨(Double.PTX.shrink (Double.PTX.fromWord_eq l).1 (Double.PTX.word_value l).1
      (k := 32) (by decide)).1,
    (Double.PTX.shrink (Double.PTX.fromWord_eq h).2 (Double.PTX.word_value h).2
      (k := 32) (by decide)).1⟩

/-- The readings of the two endpoints of ordered bounds are ordered. -/
theorem order (b : Decision.Bounds) (h : b.lo ≤ b.hi) :
    (Decision.data b).lo ≤ (Decision.data b).hi := by
  have m : Decision.value b.lo ≤ Decision.value b.hi := by
    unfold Decision.value
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  exact (Decision.lo_le _).trans (m.trans (Decision.le_hi _))

/-- A lane runs instructions 1014 to 1116 without a store. From words σ 6 and 7 of bounds
`L ≤ U < 2^232` and the first coin word it reaches 1117 with the outcome σ of
`Double.PTX.quick` in register 846: 0 to reject, 1 to accept and 2 to request the exact
comparison. The endpoint words σ come from `Double.PTX.endpoints`, whose readings are ordered
and in the range of the filter, so the statement has no hypothesis on them. -/
theorem quick (hc : (P.env t).code = (σ.kernel radix width).body)
    (hw : (P.env t).window = 0) (hU : U < 2^232) (hLU : L ≤ U)
    (ha : a.toNat % 2^32 = Fixed.word U 6) (hp : c < 2^64)
    (q : PrefixBits) (hq : c / 2^38 = q.val) (hρ : ∀ b ∈ ρ, b.1 < (σ.reg 832))
    (hs : Abs s (σ.pc 1014) (words σ L U a c ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (σ.pc 1117) (decided σ L U a c q ρ) := by
  shapes σ <;>
  · have lo : L < 2^256 := by omega
    have hi : U < 2^256 := by omega
    have lp : L / 2^192 < 2^64 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr lo
    have up : U / 2^192 + 1 < 2^64 := convertPrefix_lt hU
    obtain ⟨d₁,d₂,d₃,d₄⟩ := convertDown lp
    obtain ⟨u₁,u₂,u₃,u₄⟩ := convertUp up
    have pl := prefix_lt hp
    have r : Reach P t R M N s (σ.pc 1014) _ := ⟨s,Lane.nil s,hs⟩
    replace r := r.next fun _ h => op h hc hw rfl rfl rfl rfl (u (Fixed.word L 7))
      (convertKeep _ _)
    replace r := r.next fun _ h => op h hc hw rfl rfl rfl rfl (u (Fixed.word L 6))
      (convertKeep _ _)
    replace r := r.next fun _ h => op h hc hw rfl rfl rfl rfl (u (L / 2^192))
      (convertInsert lo)
    replace r := r.next fun _ h => op (o := convertOp .rm) h hc hw rfl rfl rfl
      (by rw [List.map_singleton,toNat_ofNat_lt lp]; exact d₁)
      (u (Double.PTX.fromWord .rm (L / 2^192)))
      (by rw [List.map_singleton,toNat_ofNat_lt lp,toNat_ofNat_lt d₂]; rfl)
    replace r := r.next fun _ h => op (o := convertMul) h hc hw rfl rfl rfl
      (by
        change convertMul.unspec [(u _).toNat,convertScale] = none
        rw [toNat_ofNat_lt d₂]
        exact d₃)
      (u (Double.PTX.endpoints ⟨L,U⟩).1)
      (by
        change convertMul.apply [(u _).toNat,convertScale] = _
        rw [toNat_ofNat_lt d₂,
          toNat_ofNat_lt (show (Double.PTX.endpoints ⟨L,U⟩).1 < 2^64 from d₄)]
        rfl)
    replace r := r.next fun _ h => op h hc hw rfl rfl rfl rfl (u (Fixed.word U 7))
      (convertKeep _ _)
    replace r := r.next fun _ h => op h hc hw rfl rfl rfl rfl (u (Fixed.word U 6))
      (mask (Fixed.word_lt U 6) ha)
    replace r := r.next fun _ h => op h hc hw rfl rfl rfl rfl (u (U / 2^192))
      (convertInsert hi)
    replace r := r.next fun _ h => op h hc hw rfl rfl rfl rfl (u (U / 2^192 + 1))
      (convertSucc up)
    replace r := r.next fun _ h => op (o := convertOp .rp) h hc hw rfl rfl rfl
      (by rw [List.map_singleton,toNat_ofNat_lt up]; exact u₁)
      (u (Double.PTX.fromWord .rp (U / 2^192 + 1)))
      (by rw [List.map_singleton,toNat_ofNat_lt up,toNat_ofNat_lt u₂]; rfl)
    replace r := r.next fun _ h => op (o := convertMul) h hc hw rfl rfl rfl
      (by
        change convertMul.unspec [(u _).toNat,convertScale] = none
        rw [toNat_ofNat_lt u₂]
        exact u₃)
      (u (Double.PTX.endpoints ⟨L,U⟩).2)
      (by
        change convertMul.apply [(u _).toNat,convertScale] = _
        rw [toNat_ofNat_lt u₂,
          toNat_ofNat_lt (show (Double.PTX.endpoints ⟨L,U⟩).2 < 2^64 from u₄)]
        rfl)
    replace r := r.next fun _ h => step h hc hw (dst := σ.reg 843) (ws := [c,38]) (v := c / 2^38)
      rfl rfl ⟨hp,by decide,trivial⟩ rfl rfl (shift_eq hp) (pl.trans (by decide))
    replace r := r.next fun _ h => step h hc hw (dst := σ.reg 844) (ws := [c / 2^38])
        (v := c / 2^38)
      rfl rfl ⟨pl.trans (by decide),trivial⟩ rfl rfl (keep_eq hp) (pl.trans (by decide))
    have r : Reach P t R M N s (σ.pc 1027) (inputs σ (Double.PTX.endpoints ⟨L,U⟩).1
        (Double.PTX.endpoints ⟨L,U⟩).2 c (words σ L U a c ρ)) := r.next fun y hy =>
      ⟨y,Lane.nil y,trim hy [(σ.reg 836,u (Double.PTX.endpoints ⟨L,U⟩).1),
        (σ.reg 842,u (Double.PTX.endpoints ⟨L,U⟩).2),(σ.reg 844,u (c / 2^38))] ⟨rfl,rfl,rfl,trivial⟩
        (Keep.push (by quick_keep) rfl) (low (words_low hρ))⟩
    have sep := Double.endpoints_separated ⟨L,U⟩
    have r := r.next fun _ h => run_of_pair hc hw d₄ u₄ hp q hq (words_low hρ)
      (pair ⟨L,U⟩ lp up) sep.1 sep.2 (order ⟨L,U⟩ hLU) h
    obtain ⟨z,k,hz⟩ := r
    exact ⟨z,k,drop hz rfl⟩

/-- One load of a scalar through an address that the registers determine. -/
theorem fetch {C : List PInstr} {pc dst w : ℕ} {sp : Win} {ad : Src Reg} {x v : UInt64}
    (h : Abs s pc ρ) (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (hi : C[pc]? = some (none,.ld .weak sp w [dst] ad)) (hx : src ρ ad = some x)
    (hr : Load (P.env t) R M sp w x.toNat v.toNat) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((dst,v)::ρ) :=
  ⟨_,Lane.load h.1 (by rw [hc,h.2.1]; exact hi) (src_ok h hw hx) hr,h.set dst v⟩

/-- Registers after the round test of instructions 1117 to 1121. -/
def routed (σ : Shape) (k : ℕ) (o : Option Bool) (ρ : SymRegs) : SymRegs :=
  (σ.reg 928,u k)::(σ.reg 846,u (code o))::ρ

/-- Instructions 1117 to 1121 load the round `k` and test the outcome σ in register 846.
An open comparison in a round other than zero continues with the exact comparison at
1122. A decided σ comparison, or round zero, continues with the status store at 4066. -/
theorem route (hc : (P.env t).code = (σ.kernel radix width).body)
    (hw : (P.env t).window = 0) (o : Option Bool) (hk : k < 2^32)
    (round : Load (P.env t) R M (.sp .param) 4 1310720 (u k).toNat)
    (hρ : ∀ b ∈ ρ, b.1 < (σ.reg 832)) (hs : Abs s (σ.pc 1117) ((σ.reg 846,u (code o))::ρ)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (if o = none ∧ k ≠ 0 then (σ.pc 1122) else (σ.pc 4066)) (routed σ k o ρ) := by
  shapes σ <;>
  · have r : Reach P t R M N s (σ.pc 1117) _ := ⟨s,Lane.nil s,hs⟩
    replace r := r.next fun _ h => fetch (dst := σ.reg 928) (x := 1310720) (v := u k) h hc hw
      rfl rfl round
    replace r := r.next fun _ h => step h hc hw (dst := σ.reg 929) (ws := [k,0])
      (v := if k = 0 then 1 else 0) rfl rfl ⟨hk.trans (by decide),by decide,trivial⟩
      rfl rfl (zeroTest hk) (by split <;> decide)
    by_cases e : k = 0
    · rw [ite_eq_left e] at r
      rw [ite_eq_right (fun h => h.2 e)]
      rcases o with _ | _ | _
      all_goals
        replace r := r.next fun _ h => step h hc hw (dst := σ.reg 930) (ws := [_,2]) (v := _)
          rfl rfl ⟨by decide,by decide,trivial⟩ rfl rfl rfl (by decide)
        replace r := r.next fun _ h => step h hc hw (dst := σ.reg 931) (ws := [_,1]) (v := 1)
          rfl rfl ⟨by decide,by decide,trivial⟩ rfl rfl rfl (by decide)
        replace r := r.next fun _ h => Block.taken h hc (dest := σ.pc 4066) (v := u 1) rfl rfl
          (by decide)
        obtain ⟨z,l,hz⟩ := r
        exact ⟨z,l,trim hz [(σ.reg 928,u k),(σ.reg 846,_)] ⟨rfl,rfl,trivial⟩ (by quick_keep) hρ⟩
    · rw [ite_eq_right e] at r
      rcases o with _ | _ | _
      · rw [ite_eq_left ⟨rfl,e⟩]
        replace r := r.next fun _ h => step h hc hw (dst := σ.reg 930) (ws := [2,2]) (v := 0)
          rfl rfl ⟨by decide,by decide,trivial⟩ rfl rfl rfl (by decide)
        replace r := r.next fun _ h => step h hc hw (dst := σ.reg 931) (ws := [0,0]) (v := 0)
          rfl rfl ⟨by decide,by decide,trivial⟩ rfl rfl rfl (by decide)
        replace r := r.next fun _ h => Block.fall h hc (dest := σ.pc 4066) rfl rfl
        obtain ⟨z,l,hz⟩ := r
        exact ⟨z,l,trim hz [(σ.reg 928,u k),(σ.reg 846,_)] ⟨rfl,rfl,trivial⟩ (by quick_keep) hρ⟩
      all_goals
        rw [ite_eq_right (fun h => by cases h.1)]
        replace r := r.next fun _ h => step h hc hw (dst := σ.reg 930) (ws := [_,2]) (v := 1)
          rfl rfl ⟨by decide,by decide,trivial⟩ rfl rfl rfl (by decide)
        replace r := r.next fun _ h => step h hc hw (dst := σ.reg 931) (ws := [1,0]) (v := 1)
          rfl rfl ⟨by decide,by decide,trivial⟩ rfl rfl rfl (by decide)
        replace r := r.next fun _ h => Block.taken h hc (dest := σ.pc 4066) (v := u 1) rfl rfl
          (by decide)
        obtain ⟨z,l,hz⟩ := r
        exact ⟨z,l,trim hz [(σ.reg 928,u k),(σ.reg 846,_)] ⟨rfl,rfl,trivial⟩ (by quick_keep) hρ⟩

/-- Instructions 1014 to 1121 without a store: the quick comparison and its three
continuations. The lane reaches 1122 exactly when `Double.PTX.quick` leaves the
comparison open in a round other than zero, and 4066 otherwise. Register 846 holds the
outcome, register 928 the round, and every register below 832 is kept. -/
theorem quickRoute (hc : (P.env t).code = (σ.kernel radix width).body)
    (hw : (P.env t).window = 0) (hU : U < 2^232) (hLU : L ≤ U)
    (ha : a.toNat % 2^32 = Fixed.word U 6) (hp : c < 2^64)
    (q : PrefixBits) (hq : c / 2^38 = q.val) (hk : k < 2^32)
    (round : Load (P.env t) R M (.sp .param) 4 1310720 (u k).toNat)
    (hρ : ∀ b ∈ ρ, b.1 < (σ.reg 832)) (hs : Abs s (σ.pc 1014) (words σ L U a c ρ)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (if Double.PTX.quick ⟨L,U⟩ q = none ∧ k ≠ 0 then (σ.pc 1122) else (σ.pc 4066))
        (routed σ k (Double.PTX.quick ⟨L,U⟩ q) (words σ L U a c ρ)) := by
  have r : Reach P t R M N s (σ.pc 1014) _ := ⟨s,Lane.nil s,hs⟩
  replace r := r.next fun _ h => quick hc hw hU hLU ha hp q hq hρ h
  exact r.next fun _ h => route hc hw _ hk round (words_low hρ) h

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Quick
