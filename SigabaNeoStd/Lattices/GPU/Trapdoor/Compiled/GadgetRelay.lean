import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetShuffleSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetWinnerSites

/-!
# Relaying the winning lane after a vote of `gadget_kernel`

Once a lane of the group wins, a round of `GadgetStream::sample` broadcasts
the candidate and the test of the winner to the eight lanes of the
coefficient. The decoded body holds this code twice, directly after the two
winner selections. With `pc` and `base` of the selection, a copy is

| instruction | operation                                        |
|------------:|--------------------------------------------------|
|     `pc+10` | shuffle the high half `base+8` into `base+10`    |
|     `pc+11` | shuffle the low half `base+7` into `base+12`     |
|     `pc+12` | pack the two halves into `base+14`               |
|     `pc+13` | compare the own test with 1 into `base+15`       |
|     `pc+14` | select the flag `base+16` of that comparison     |
|     `pc+15` | shuffle the test into `base+17`                  |

A `Stage` names the selection and the register of the test. Lane `l` holds
the candidate `values l` and the test `codes l`, and lane `w` wins.

* `high_ready` and `low_ready` show that the lane is ready for the first two
  shuffles, the second one after the cast of the first.
* `relay` runs the three local instructions after both casts, shows that the
  lane is ready for the third shuffle and lists the registers after its
  cast: the test and the candidate of the winner, the flag of the own test,
  the winner, the next round counter and the shuffle control.

The statements apply to any machine whose code holds the stage. `first` and
`second` are the two stages of the kernel.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Relay
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Entry (machine Id)
open White.Entry (look_skip)

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {ρ : SymRegs} {C : List PInstr} {values : ℕ → UInt64} {codes : ℕ → ℕ}
  {c w k l : ℕ}

/-! ## The halves of a candidate -/

/-- The high half of the candidate of lane `j`. -/
def hi (values : ℕ → UInt64) (j : ℕ) : ℕ := bits (values j).toNat 32 32

/-- The low half of the candidate of lane `j`. -/
def lo (values : ℕ → UInt64) (j : ℕ) : ℕ := bits (values j).toNat 0 32

theorem hi_lt (values : ℕ → UInt64) (j : ℕ) : hi values j < 2^32 :=
  Nat.mod_lt _ (by decide)

theorem lo_lt (values : ℕ → UInt64) (j : ℕ) : lo values j < 2^32 :=
  Nat.mod_lt _ (by decide)

/-- The two halves give the candidate back. -/
theorem join (values : ℕ → UInt64) (j : ℕ) :
    lo values j + 2^32*hi values j = (values j).toNat := by
  have lt := (values j).toNat_lt
  unfold hi lo bits
  omega

private theorem halfWord (x : UInt64) (a : ℕ) :
    (u (bits x.toNat a 32)).toNat = bits x.toNat a 32 :=
  toNat_ofNat_lt (by unfold bits; omega)

/-- `mov.b64 {lo,hi}` on the two shuffled halves of the winner. -/
theorem packWord (values : ℕ → UInt64) (w : ℕ) :
    (AluOp.pack 32).apply
      ([u (lo values w % 2^32),u (hi values w % 2^32)].map UInt64.toNat) =
        (values w).toNat := by
  have hl := lo_lt values w
  have hh := hi_lt values w
  have e := join values w
  change cat 32 (u (hi values w % 2^32)).toNat (u (lo values w % 2^32)).toNat = _
  rw [toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega)]
  unfold cat
  omega

/-- The comparison of a test with 1. -/
theorem testWord {n : ℕ} (hn : n ≤ 2) :
    eval (.setp .eq 32 true) [u n,UInt64.ofNat 1] = some (if n = 1 then 1 else 0) := by
  change some (if (u n).toNat % 2^32 = (UInt64.ofNat 1).toNat % 2^32 then (1 : UInt64) else 0) = _
  rw [toNat_ofNat_lt (show n < 2^64 by omega),Nat.mod_eq_of_lt (show n < 2^32 by omega)]
  rfl

/-- The flag of the comparison as a 32-bit word. -/
theorem flagWord (n : ℕ) :
    eval .selp [UInt64.ofNat 1,UInt64.ofNat 0,if n = 1 then 1 else 0] =
      some (u (if n = 1 then 1 else 0)) := by
  by_cases e : n = 1
  · rw [ite_eq_left e,ite_eq_left e]
    rfl
  · rw [ite_eq_right e,ite_eq_right e]
    rfl

/-! ## Symbolic banks -/

private theorem look_head {a : ℕ} {y : UInt64} : look ((a,y) :: ρ) a = some y := by
  rw [look,Nat.beq_refl]
  rfl

private theorem reg {a : ℕ} {y : UInt64} (ha : look ρ a = some y) :
    Block.src ρ (.reg a) = some y := ha

private theorem one {a : ℕ} {y : UInt64} (ha : look ρ a = some y) :
    sources ρ [.reg a] = some [y] := by
  rw [sources,reg ha]
  rfl

private theorem two {a b : ℕ} {y z : UInt64} (ha : look ρ a = some y) (hb : look ρ b = some z) :
    sources ρ [.reg a,.reg b] = some [y,z] := by
  rw [sources,reg ha,Option.bind_some,one hb]
  rfl

private theorem withOne {a : ℕ} {y : UInt64} (ha : look ρ a = some y) :
    sources ρ [.reg a,.imm 1] = some [y,UInt64.ofNat 1] := by
  rw [sources,reg ha]
  rfl

private theorem choice {a : ℕ} {y : UInt64} (ha : look ρ a = some y) :
    sources ρ [.imm 1,.imm 0,.reg a] = some [UInt64.ofNat 1,UInt64.ofNat 0,y] := by
  have e : sources ρ [.reg a] = some [y] := one ha
  simp only [sources] at e ⊢
  rw [e]
  rfl

private theorem aluOne {o : AluOp} {d pc : ℕ} {as : List (Src ℕ)} {xs : List UInt64}
    {y : UInt64} (h : Abs s pc ρ) (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (hi : C[pc]? = some (none,.alu o d as)) (hs : sources ρ as = some xs)
    (he : eval o xs = some y) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((d,y) :: ρ) := by
  obtain ⟨val,unspec,arity⟩ := eval_ok he
  obtain ⟨vals,len⟩ := sources_ok h hw hs
  exact aluStep h hc hi (len.trans arity) _ vals unspec y val

/-- A bank that holds a list of entries and agrees with `ρ` on every other
register holds everything that the entries in front of `ρ` list. -/
theorem sub_append {σ : SymRegs} {r : ℕ} {y : UInt64} : ∀ {τ : SymRegs}, Live σ τ →
    ((∀ e ∈ τ, e.1 ≠ r) → look ρ r = some y → look σ r = some y) →
    look (τ ++ ρ) r = some y → look σ r = some y
  | [], _, rest, h => rest (fun _ he => absurd he List.not_mem_nil) h
  | (a,x) :: τ, ⟨h₁,h₂⟩, rest, h => by
    rw [List.cons_append] at h
    unfold look at h
    cases hb : Nat.beq a r <;> rw [hb] at h
    · have ne : a ≠ r := fun e => by subst e; simp at hb
      refine sub_append h₂ (fun other => rest fun e he => ?_) h
      rcases List.mem_cons.mp he with rfl|he
      · exact ne
      · exact other e he
    · obtain rfl := Nat.eq_of_beq_eq_true hb
      cases h
      exact h₁

/-! ## One copy of the relay -/

/-- One copy of the relay: the winner selection in front of it and the
register of the test. -/
structure Stage where
  /-- The winner selection that the relay follows. -/
  win : Winner.Site
  /-- Register of the test of the own candidate. -/
  code : ℕ

namespace Stage

/-- The shuffle of the high half. -/
def high (st : Stage) : Shuffle.Site :=
  ⟨st.win.pc+10,st.win.base+8,st.win.base+4,st.win.base+9,190,st.win.base+10,st.win.base+11⟩

/-- The shuffle of the low half. -/
def low (st : Stage) : Shuffle.Site :=
  ⟨st.win.pc+11,st.win.base+7,st.win.base+4,st.win.base+9,190,st.win.base+12,st.win.base+13⟩

/-- The shuffle of the test. -/
def test (st : Stage) : Shuffle.Site :=
  ⟨st.win.pc+15,st.code,st.win.base+4,st.win.base+9,190,st.win.base+17,st.win.base+18⟩

/-- The code holds the three local instructions between the shuffles. -/
def Code (st : Stage) (C : List PInstr) : Prop :=
  C[st.win.pc+12]? = some (none,.alu (.pack 32) (st.win.base+14)
      [.reg (st.win.base+12),.reg (st.win.base+10)]) ∧
    C[st.win.pc+13]? = some (none,.alu (.setp .eq 32 true) (st.win.base+15)
      [.reg st.code,.imm 1]) ∧
    C[st.win.pc+14]? = some (none,.alu .selp (st.win.base+16)
      [.imm 1,.imm 0,.reg (st.win.base+15)])

/-- The relay writes neither the test register nor the mask register. -/
def Fresh (st : Stage) : Prop := st.code < st.win.base ∧ 190 < st.win.base

instance (st : Stage) : Decidable st.Fresh := by
  unfold Fresh
  infer_instance

/-- The bank lists none of the registers that the relay overwrites or drops. -/
def Clean (st : Stage) (ρ : SymRegs) : Prop :=
  ∀ r, st.win.base+7 ≤ r → r ≤ st.win.base+18 → look ρ r = none

/-- The bank after the shuffle of the high half. -/
def raised (st : Stage) (values : ℕ → UInt64) (c w l : ℕ) (ρ : SymRegs) : SymRegs :=
  (st.win.base+11,1) :: (st.win.base+10,u (hi values w % 2^32)) ::
    (st.win.results w c (values l) ++ ρ)

/-- The bank after the shuffle of the low half. -/
def lowered (st : Stage) (values : ℕ → UInt64) (c w l : ℕ) (ρ : SymRegs) : SymRegs :=
  (st.win.base+13,1) :: (st.win.base+12,u (lo values w % 2^32)) :: st.raised values c w l ρ

/-- The bank in front of the shuffle of the test. -/
def packed (st : Stage) (values : ℕ → UInt64) (codes : ℕ → ℕ) (c w l : ℕ) (ρ : SymRegs) :
    SymRegs :=
  (st.win.base+16,u (if codes l = 1 then 1 else 0)) ::
    (st.win.base+15,if codes l = 1 then 1 else 0) ::
    (st.win.base+14,values w) :: st.lowered values c w l ρ

/-- The registers that the rest of the round reads: the test and the
candidate of the winner, the flag of the own test, the winner, the next
round counter and the shuffle control. -/
def payload (st : Stage) (values : ℕ → UInt64) (codes : ℕ → ℕ) (c w l : ℕ) : SymRegs :=
  [(st.win.base+17,u (codes w)),(st.win.base+16,u (if codes l = 1 then 1 else 0)),
    (st.win.base+14,values w),(st.win.base+4,u w),(st.win.base+6,u (c+w+1)),
    (st.win.base+9,6175)]

end Stage

variable {st : Stage}

/-- The lane is ready for the shuffle of the high half. -/
theorem high_ready (fresh : st.Fresh) (hw : w < 8)
    (h : Abs s st.win.next (st.win.results w c (values l) ++ ρ))
    (mask : look ρ 190 = some (u (255*2^(k%4*8)))) :
    st.high.Ready (hi values) w (k%4) l s := by
  obtain ⟨-,f190⟩ := fresh
  simp only [Winner.Site.results,List.cons_append,List.nil_append] at h
  refine Shuffle.ready_abs (v := st.high) (a := u (bits (values l).toNat 32 32)) hw h
    ?_ ?_ ?_ ?_ (halfWord _ _)
  · change look _ (st.win.base+8) = _
    repeat rw [look_skip (by omega)]
    exact look_head
  · change look _ (st.win.base+4) = _
    exact look_head
  · change look _ (st.win.base+9) = _
    repeat rw [look_skip (by omega)]
    exact look_head
  · change look _ 190 = _
    repeat rw [look_skip (by omega)]
    exact mask

/-- The bank after the cast of the high half. -/
theorem high_abs (h : Abs s st.win.next (st.win.results w c (values l) ++ ρ)) :
    Abs (st.high.cast (hi values) w s) (st.win.pc+11) (st.raised values c w l ρ) :=
  Shuffle.Site.cast_abs (v := st.high) (hi values) w h

/-- After the cast of the high half the lane is ready for the shuffle of the
low half. -/
theorem low_ready (fresh : st.Fresh) (hw : w < 8)
    (h : Abs s st.win.next (st.win.results w c (values l) ++ ρ))
    (mask : look ρ 190 = some (u (255*2^(k%4*8)))) :
    st.low.Ready (lo values) w (k%4) l (st.high.cast (hi values) w s) := by
  obtain ⟨-,f190⟩ := fresh
  have h₁ := high_abs h
  simp only [Stage.raised,Winner.Site.results,List.cons_append,List.nil_append] at h₁
  refine Shuffle.ready_abs (v := st.low) (a := u (bits (values l).toNat 0 32)) hw h₁
    ?_ ?_ ?_ ?_ (halfWord _ _)
  · change look _ (st.win.base+7) = _
    repeat rw [look_skip (by omega)]
    exact look_head
  · change look _ (st.win.base+4) = _
    repeat rw [look_skip (by omega)]
    exact look_head
  · change look _ (st.win.base+9) = _
    repeat rw [look_skip (by omega)]
    exact look_head
  · change look _ 190 = _
    repeat rw [look_skip (by omega)]
    exact mask

/-- The bank after the casts of both halves. -/
theorem low_abs (h : Abs s st.win.next (st.win.results w c (values l) ++ ρ)) :
    Abs (st.low.cast (lo values) w (st.high.cast (hi values) w s)) (st.win.pc+12)
      (st.lowered values c w l ρ) :=
  Shuffle.Site.cast_abs (v := st.low) (lo values) w (high_abs h)

/-- The three local instructions between the shuffles: the candidate of the
winner and the flag of the own test. -/
theorem pack (code : st.Code C) (fresh : st.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (small : ∀ j, codes j ≤ 2)
    (h : Abs s (st.win.pc+12) (st.lowered values c w l ρ))
    (test : look ρ st.code = some (u (codes l))) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (st.win.pc+15) (st.packed values codes c w l ρ) := by
  obtain ⟨fcode,-⟩ := fresh
  obtain ⟨c₀,c₁,c₂⟩ := code
  simp only [Stage.lowered,Stage.raised,Winner.Site.results,List.cons_append,
    List.nil_append] at h
  obtain ⟨a,first,ha⟩ := aluStep (R := R) (M := M) (N := N) h hc c₀ rfl _
    (sources_ok h hw (two (y := u (lo values w % 2^32)) (z := u (hi values w % 2^32))
      (by rw [look_skip (by omega)]; exact look_head)
      (by repeat rw [look_skip (by omega)]
          exact look_head))).1 rfl (values w) (packWord values w)
  obtain ⟨b,second,hb⟩ := aluOne (R := R) (M := M) (N := N) ha hc hw c₁
    (withOne (y := u (codes l)) (by
      repeat rw [look_skip (by omega)]
      exact test)) (testWord (small l))
  obtain ⟨z,third,hz⟩ := aluOne (R := R) (M := M) (N := N) hb hc hw c₂
    (choice look_head) (flagWord (codes l))
  refine ⟨z,first.before (second.before third),?_⟩
  simpa only [Stage.packed,Stage.lowered,Stage.raised,Winner.Site.results,List.cons_append,
    List.nil_append] using hz

/-- Before the shuffle of the test the lane is ready for it. -/
theorem test_ready {z : Thread} (fresh : st.Fresh) (small : ∀ j, codes j ≤ 2) (hw : w < 8)
    (h : Abs z (st.win.pc+15) (st.packed values codes c w l ρ))
    (mask : look ρ 190 = some (u (255*2^(k%4*8))))
    (test : look ρ st.code = some (u (codes l))) :
    st.test.Ready codes w (k%4) l z := by
  obtain ⟨fcode,f190⟩ := fresh
  have bound := small l
  simp only [Stage.packed,Stage.lowered,Stage.raised,Winner.Site.results,List.cons_append,
    List.nil_append] at h
  refine Shuffle.ready_abs (v := st.test) (a := u (codes l)) hw h ?_ ?_ ?_ ?_
    (toNat_ofNat_lt (by omega))
  · change look _ st.code = _
    repeat rw [look_skip (by omega)]
    exact test
  · change look _ (st.win.base+4) = _
    repeat rw [look_skip (by omega)]
    exact look_head
  · change look _ (st.win.base+9) = _
    repeat rw [look_skip (by omega)]
    exact look_head
  · change look _ 190 = _
    repeat rw [look_skip (by omega)]
    exact mask

/-- The registers after the cast of the test. -/
theorem test_abs {z : Thread} (small : ∀ j, codes j ≤ 2) (clean : st.Clean ρ)
    (h : Abs z (st.win.pc+15) (st.packed values codes c w l ρ)) :
    Abs (st.test.cast codes w z) (st.win.pc+16) (st.payload values codes c w l ++ ρ) := by
  have bound := small w
  have h₁ := Shuffle.Site.cast_abs (v := st.test) codes w h
  rw [Nat.mod_eq_of_lt (show codes w < 2^32 by omega)] at h₁
  refine h₁.sub fun r y hy => sub_append ?_ ?_ hy
  · simp only [Stage.test,Stage.payload,Stage.packed,Stage.lowered,Stage.raised,
      Winner.Site.results,List.cons_append,List.nil_append,Live]
    refine ⟨?_,?_,?_,?_,?_,?_,trivial⟩ <;>
      · repeat rw [look_skip (by omega)]
        exact look_head
  · intro other hr
    have n₁ := other (st.win.base+17,u (codes w)) (by simp [Stage.payload])
    have n₂ := other (st.win.base+16,u (if codes l = 1 then 1 else 0)) (by simp [Stage.payload])
    have n₃ := other (st.win.base+14,values w) (by simp [Stage.payload])
    have n₄ := other (st.win.base+4,u w) (by simp [Stage.payload])
    have n₅ := other (st.win.base+6,u (c+w+1)) (by simp [Stage.payload])
    have n₆ := other (st.win.base+9,6175) (by simp [Stage.payload])
    simp only at n₁ n₂ n₃ n₄ n₅ n₆
    have range : r < st.win.base+7 ∨ st.win.base+18 < r := by
      by_contra no
      have none := clean r (by omega) (by omega)
      rw [none] at hr
      cases hr
    simp only [Stage.test,Stage.packed,Stage.lowered,Stage.raised,Winner.Site.results,
      List.cons_append,List.nil_append]
    repeat rw [look_skip (by omega)]
    exact hr

/-- After the casts of both halves the lane packs the candidate of the
winner, flags its own test, is ready for the shuffle of the test and holds
the payload after its cast. -/
theorem relay (code : st.Code C) (fresh : st.Fresh) (hc : (P.env t).code = C)
    (hw' : (P.env t).window = 0) (small : ∀ j, codes j ≤ 2) (hw : w < 8)
    (clean : st.Clean ρ)
    (h : Abs s st.win.next (st.win.results w c (values l) ++ ρ))
    (mask : look ρ 190 = some (u (255*2^(k%4*8))))
    (test : look ρ st.code = some (u (codes l))) :
    ∃ z, Lane P t R M N (st.low.cast (lo values) w (st.high.cast (hi values) w s)) z blank ∧
      st.test.Ready codes w (k%4) l z ∧
      Abs (st.test.cast codes w z) (st.win.pc+16) (st.payload values codes c w l ++ ρ) := by
  obtain ⟨z,run,hz⟩ := pack (R := R) (M := M) (N := N) code fresh hc hw' small (low_abs h) test
  exact ⟨z,run,test_ready fresh small hw hz mask test,test_abs small clean hz⟩

/-! ## The two copies of the kernel -/

/-- The relay after the selection of instruction 397. -/
def first : Stage := ⟨Winner.first,208⟩

/-- The relay after the selection of instruction 2855. -/
def second : Stage := ⟨Winner.second,2414⟩

theorem first_code : first.Code gadget_kernel.body := ⟨rfl,rfl,rfl⟩

theorem second_code : second.Code gadget_kernel.body := ⟨rfl,rfl,rfl⟩

theorem first_fresh : first.Fresh := by decide

theorem second_fresh : second.Fresh := by decide

/-- The registers of the first copy after its three shuffles. -/
def payload₁ (values : ℕ → UInt64) (codes : ℕ → ℕ) (c w l : ℕ) : SymRegs :=
  [(363,u (codes w)),(362,u (if codes l = 1 then 1 else 0)),(360,values w),(350,u w),
    (352,u (c+w+1)),(355,6175)]

/-- The registers of the second copy after its three shuffles. -/
def payload₂ (values : ℕ → UInt64) (codes : ℕ → ℕ) (c w l : ℕ) : SymRegs :=
  [(2571,u (codes w)),(2570,u (if codes l = 1 then 1 else 0)),(2568,values w),(2558,u w),
    (2560,u (c+w+1)),(2563,6175)]

variable {p : Entry.Params} {i : Id p}

/-- The first copy: both readiness facts and the relay. -/
theorem stage₁ (small : ∀ j, codes j ≤ 2) (hw : w < 8)
    (clean : ∀ r, 345 ≤ r → look ρ r = none)
    (h : Abs s 407 (Winner.first.results w c (values l) ++ ρ))
    (mask : look ρ 190 = some (u (255*2^(k%4*8))))
    (test : look ρ 208 = some (u (codes l))) :
    Shuffle.high₁.Ready (hi values) w (k%4) l s ∧
      Shuffle.low₁.Ready (lo values) w (k%4) l (Shuffle.high₁.cast (hi values) w s) ∧
      ∃ z, Lane (machine p) i R M N
          (Shuffle.low₁.cast (lo values) w (Shuffle.high₁.cast (hi values) w s)) z blank ∧
        Shuffle.test₁.Ready codes w (k%4) l z ∧
        Abs (Shuffle.test₁.cast codes w z) 413 (payload₁ values codes c w l ++ ρ) :=
  ⟨high_ready (st := first) first_fresh hw h mask,
    low_ready (st := first) first_fresh hw h mask,
    relay (st := first) first_code first_fresh (Entry.code i) (Entry.window i) small hw
      (fun r lower _ => clean r (le_trans (by decide) lower)) h mask test⟩

/-- The second copy: both readiness facts and the relay. -/
theorem stage₂ (small : ∀ j, codes j ≤ 2) (hw : w < 8)
    (clean : ∀ r, 2553 ≤ r → look ρ r = none)
    (h : Abs s 2865 (Winner.second.results w c (values l) ++ ρ))
    (mask : look ρ 190 = some (u (255*2^(k%4*8))))
    (test : look ρ 2414 = some (u (codes l))) :
    Shuffle.high₂.Ready (hi values) w (k%4) l s ∧
      Shuffle.low₂.Ready (lo values) w (k%4) l (Shuffle.high₂.cast (hi values) w s) ∧
      ∃ z, Lane (machine p) i R M N
          (Shuffle.low₂.cast (lo values) w (Shuffle.high₂.cast (hi values) w s)) z blank ∧
        Shuffle.test₂.Ready codes w (k%4) l z ∧
        Abs (Shuffle.test₂.cast codes w z) 2871 (payload₂ values codes c w l ++ ρ) :=
  ⟨high_ready (st := second) second_fresh hw h mask,
    low_ready (st := second) second_fresh hw h mask,
    relay (st := second) second_code second_fresh (Entry.code i) (Entry.window i) small hw
      (fun r lower _ => clean r (le_trans (by decide) lower)) h mask test⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Relay
