import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDraw
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTieGuard

/-!
# The lanes of a draw that do not enter the exact comparison

After the three relay shuffles of a round every lane holds the test of the
winning candidate. Only the winner of a tied round runs the exact comparison.
This file follows every other lane from `Draw.Sent` to the acceptance shuffle
or to the failure exit.

| path    | test of the winner | cursor at the shuffle | instructions            |
|---------|--------------------|-----------------------|-------------------------|
| `quick` | accepted           | `c+w+1`               | 413 to 415, 2484        |
| `lose`  | tied, with room    | `c+w+1+3`             | 413 to 420, 2484        |
| `short` | tied, without room | none                  | 413 to 418, exit 5019   |

The digit site runs instructions 2871 to 2882 and 4948 with the failure exit
4961.

## How to use

* `kept` lists the registers that the conversion in front of the acceptance
  shuffle, the shuffle and the rest of the round read. `land` runs the
  conversion from any bank that holds them and returns `Draw.Ready`.
* `quick` applies to every lane of a round whose winner is accepted.
* `lose` applies to every lane other than the winner of a tied round with
  room for the three tie words. The bit `b` is the result of the exact
  comparison of the winner.
* `short` applies to every lane of a tied round without room.

Every lane reads and writes no memory.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling.Draw
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Entry (Params Id machine lane)
open White.Entry (look_skip)
open Read (attempts)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {p : Params} {t : Id p} {R : WriteSet} {M N : Mem} {s : Thread} {ρ : SymRegs}
  {f : ℕ → Word64} {k c w n : ℕ} {b : Bool}

/-- Proves a `Live` statement whose lookups all reduce. -/
local macro "live" : tactic => `(tactic| repeat first | exact trivial | refine ⟨rfl,?_⟩)

/-! ## The tests and the flags -/

theorem codes_accept {d : Draw} (verdict : Trial.verdict d.param (f w) = some true) :
    d.codes f w = 1 := by
  rw [codes,verdict]
  rfl

theorem codes_tie {d : Draw} (verdict : Trial.verdict d.param (f w) = none) :
    d.codes f w = 2 := by
  rw [codes,verdict]
  rfl

/-- The initial flag of a lane: its own test is an acceptance. -/
noncomputable def own (d : Draw) (f : ℕ → Word64) (l : ℕ) : ℕ :=
  if d.codes f l = 1 then 1 else 0

theorem own_le (d : Draw) (f : ℕ → Word64) (l : ℕ) : d.own f l ≤ 1 := by
  unfold own
  split <;> omega

/-- The winner sends the bit `b`. -/
theorem flags_winner (d : Draw) (f : ℕ → Word64) (w : ℕ) (b : Bool) :
    d.flags f w b w = b.toNat :=
  ite_eq_left rfl

/-- Every other lane sends its initial flag. -/
theorem flags_other {d : Draw} {l : ℕ} (ne : w ≠ l) : d.flags f w b l = d.own f l :=
  ite_eq_right (Ne.symm ne)

/-- An accepted winner also sends its initial flag. -/
theorem flags_accept {d : Draw} (code : d.codes f w = 1) (l : ℕ) :
    d.flags f w true l = d.own f l := by
  by_cases e : l = w
  · subst e
    rw [flags_winner,own,ite_eq_left code]
    rfl
  · exact flags_other (Ne.symm e)

/-! ## The conversion and the acceptance shuffle -/

/-- The conversion of the flag and the shuffle `v` behind it. The lane is
ready for the shuffle, and after its cast the bank lists the received word
in front of the earlier registers. -/
private theorem send {v : Shuffle.Site} {a pc e l : ℕ} {F : ℕ → ℕ}
    (code : gadget_kernel.body[pc]? = some (none,.alu (.cvt 32 16 true) v.src [.reg a]))
    (line : v.pc = pc+1) (idx : v.src ≠ v.idx) (ctl : v.src ≠ v.ctl) (mask : v.src ≠ v.mask)
    (hw : w < 8) (he : e ≤ 1) (h : Abs s pc ρ) (flag : look ρ a = some (u e))
    (index : look ρ v.idx = some (u w)) (control : look ρ v.ctl = some 6175)
    (member : look ρ v.mask = some (u (255*2^(k%4*8)))) (sent : e = F l) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ v.Ready F w (k%4) l z ∧
      Abs (v.cast F w z) (pc+1+1) ((v.flag,1)::(v.dst,u (F w % 2^32))::(v.src,u e)::ρ) := by
  have args : sources ρ [.reg a] = some [u e] := by
    rw [sources,show Block.src ρ (.reg a) = some (u e) from flag]
    rfl
  have vals := (sources_ok h (Entry.window t) args).1
  rw [List.map_cons,List.map_nil,toNat_ofNat_lt (by omega)] at vals
  obtain ⟨z,run,hz⟩ := aluStep (R := R) (M := M) (N := N) h (Entry.code t) code rfl [e] vals
    (by interval_cases e <;> rfl) (u e) (by
      rw [toNat_ofNat_lt (by omega)]
      interval_cases e <;> rfl)
  have hz' : Abs z v.pc ((v.src,u e)::ρ) := line ▸ hz
  refine ⟨z,run,?_,Shuffle.Site.cast_abs (v := v) F w hz⟩
  refine Shuffle.ready_abs (v := v) (a := u e) hw hz' ?_ ?_ ?_ ?_ ?_
  · rw [look,Nat.beq_refl]
    rfl
  · rw [look_skip idx]
    exact index
  · rw [look_skip ctl]
    exact control
  · rw [look_skip mask]
    exact member
  · rw [toNat_ofNat_lt (by omega)]
    exact sent

/-- The instruction of the conversion in front of the acceptance shuffle. -/
def gate : Draw → ℕ
  | .lift _ => 2484
  | .digit .. => 4948

/-- The registers that the end of a round reads at the conversion: the cursor
`n`, the initial flag, the candidate and the index of the winner and the
shuffle control, in front of the context of the round. -/
noncomputable def kept (d : Draw) (f : ℕ → Word64) (c w n : ℕ) (t : Id p) : SymRegs :=
  match d with
  | .lift v =>
    [(193,u n),(362,u (d.own f (lane t))),(360,Vote.value d.param f w),(350,u w),(355,6175)] ++
      Context.lift t v c
  | .digit i x _ _ =>
    [(193,u n),(2570,u (d.own f (lane t))),(2568,Vote.value d.param f w),(2558,u w),
      (2563,6175)] ++ Context.digit t i x c

private theorem bit_word (b : Bool) : b.toNat % 2^32 = b.toNat := by
  cases b <;> rfl

private theorem peel {a r : ℕ} {x y : UInt64} {γ : SymRegs}
    (h : look ((a,x)::γ) r = some y) : (r = a ∧ y = x) ∨ (r ≠ a ∧ look γ r = some y) := by
  by_cases e : a = r
  · subst e
    rw [look,Nat.beq_refl] at h
    exact .inl ⟨rfl,(Option.some.inj h).symm⟩
  · rw [look_skip e] at h
    exact .inr ⟨Ne.symm e,h⟩

private theorem head {a : ℕ} {x : UInt64} {γ : SymRegs} : look ((a,x)::γ) a = some x := by
  rw [look,Nat.beq_refl]
  rfl

/-- The bank after the acceptance shuffle holds the registers of the tail:
the received bit, the cursor and the candidate of the winner in front of a
context `γ` below the registers of the round. The cursor of `γ` is hidden on
both sides. -/
private theorem tail {γ : SymRegs} {B F D S A V I C r : ℕ} {o bit e cur a j i c y : UInt64}
    (low : ∀ e ∈ γ, e.1 < B) (hB : 193 < B) (hF : B ≤ F) (hD : B ≤ D) (hS : B ≤ S)
    (hA : B ≤ A) (hV : B ≤ V) (hI : B ≤ I) (hC : B ≤ C) (FD : F ≠ D)
    (VF : V ≠ F) (VD : V ≠ D) (VS : V ≠ S) (VA : V ≠ A)
    (h : look ((D,bit)::(193,cur)::(V,j)::γ) r = some y) :
    look ((F,o)::(D,bit)::(S,e)::(193,cur)::(A,a)::(V,j)::(I,i)::(C,c)::γ) r = some y := by
  rcases peel h with ⟨rfl,rfl⟩ | ⟨n₁,h⟩
  · rw [look_skip FD]
    exact head
  rcases peel h with ⟨rfl,rfl⟩ | ⟨n₂,h⟩
  · rw [look_skip (by omega),look_skip (by omega),look_skip (by omega)]
    exact head
  rcases peel h with ⟨rfl,rfl⟩ | ⟨n₃,h⟩
  · rw [look_skip VF.symm,look_skip VD.symm,look_skip VS.symm,look_skip (by omega),
      look_skip VA.symm]
    exact head
  obtain ⟨m,hm,rfl⟩ := Sum.DecisionFirst.FP.look_mem h
  have lt := low m hm
  rw [look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (Ne.symm n₂),
    look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega)]
  exact h

/-- The registers of a lane after the three relay shuffles, as `Sent` lists
them. -/
noncomputable def bank (d : Draw) (f : ℕ → Word64) (c w : ℕ) (t : Id p) : SymRegs :=
  d.relay.payload (Vote.value d.param f) (d.codes f) c w (lane t) ++ d.offered f c t

/-- The guard writes no register below this one besides the cursor and, at
the digit site, registers 2288 and 2315. -/
def top : Draw → ℕ
  | .lift _ => 365
  | .digit .. => 2573

/-- The context of a digit round lies below register 2399 and lists neither
register that the guard clears. -/
private theorem digit_regs {i : ℕ} {x : ℤ} :
    ∀ e ∈ Context.digit t i x c, e.1 < 2399 ∧ e.1 ≠ 2288 ∧ e.1 ≠ 2315 := by
  simp [Context.digit,Reciprocal.inverted,Reciprocal.factors,Context.retained,
    Reciprocal.carried,Context.fixed,Context.destination,Entry.initial]

/-- A bank holds the registers `kept` once it holds the cursor `n` and
agrees with the registers after the relay on everything that the guard does
not write. -/
theorem hold (d : Draw) {σ : SymRegs} (cur : look σ 193 = some (u n))
    (keep : ∀ r, r ≠ 193 → r < d.top → r ≠ 2288 → r ≠ 2315 →
      look σ r = look (d.bank f c w t) r) :
    ∀ r y, look (d.kept f c w n t) r = some y → look σ r = some y := by
  intro r y hy
  cases d with
  | lift v =>
    have keep : ∀ r, r ≠ 193 → r < 365 → r ≠ 2288 → r ≠ 2315 →
        look σ r = look ((Draw.lift v).bank f c w t) r := keep
    refine Relay.sub_append (τ := [(193,u n),(362,u ((Draw.lift v).own f (lane t))),
      (360,Vote.value (Draw.lift v).param f w),(350,u w),(355,6175)])
      ⟨cur,(keep 362 (by decide) (by decide) (by decide) (by decide)).trans rfl,
        (keep 360 (by decide) (by decide) (by decide) (by decide)).trans rfl,
        (keep 350 (by decide) (by decide) (by decide) (by decide)).trans rfl,
        (keep 355 (by decide) (by decide) (by decide) (by decide)).trans rfl,trivial⟩
      (fun other hr => ?_) hy
    have ne := other (193,u n) (by simp)
    obtain ⟨e,he,rfl⟩ := Sum.DecisionFirst.FP.look_mem hr
    have lt := (Context.lift_regs e he).1
    rw [keep e.1 (Ne.symm ne) (lt.trans (by decide)) (by omega) (by omega)]
    change look ((363,_)::(362,_)::(360,_)::(350,_)::(352,_)::(355,_)::(344,_)::(208,_)::
      (210,_)::(209,_)::(211,_)::(242,_)::(243,_)::Context.lift t v c) e.1 = some y
    repeat rw [look_skip (by omega)]
    exact hr
  | digit i x hi hx =>
    have keep : ∀ r, r ≠ 193 → r < 2573 → r ≠ 2288 → r ≠ 2315 →
        look σ r = look ((Draw.digit i x hi hx).bank f c w t) r := keep
    refine Relay.sub_append (τ := [(193,u n),(2570,u ((Draw.digit i x hi hx).own f (lane t))),
      (2568,Vote.value (Draw.digit i x hi hx).param f w),(2558,u w),(2563,6175)])
      ⟨cur,(keep 2570 (by decide) (by decide) (by decide) (by decide)).trans rfl,
        (keep 2568 (by decide) (by decide) (by decide) (by decide)).trans rfl,
        (keep 2558 (by decide) (by decide) (by decide) (by decide)).trans rfl,
        (keep 2563 (by decide) (by decide) (by decide) (by decide)).trans rfl,trivial⟩
      (fun other hr => ?_) hy
    have ne := other (193,u n) (by simp)
    obtain ⟨e,he,rfl⟩ := Sum.DecisionFirst.FP.look_mem hr
    obtain ⟨lt,h2288,h2315⟩ := digit_regs e he
    rw [keep e.1 (Ne.symm ne) (lt.trans (by decide)) h2288 h2315]
    by_cases h56 : e.1 = 2256
    · rw [h56] at hr ⊢
      exact hr
    by_cases h60 : e.1 = 2260
    · rw [h60] at hr ⊢
      exact hr
    change look ((2571,_)::(2570,_)::(2568,_)::(2558,_)::(2560,_)::(2563,_)::(2552,_)::
      (2414,_)::(2402,_)::(2415,_)::(2416,_)::(2450,_)::(2451,_)::(2256,_)::(2260,_)::
      Context.digit t i x c) e.1 = some y
    repeat rw [look_skip (by omega)]
    exact hr

/-- The conversion in front of the acceptance shuffle, from any bank that
holds the registers `kept`. The lane sends its initial flag. -/
theorem land (d : Draw) (hw : w < 8) (ht : Entry.coeff t = k) (h : Abs s d.gate ρ)
    (keep : ∀ r y, look (d.kept f c w n t) r = some y → look ρ r = some y)
    (sent : d.own f (lane t) = d.flags f w b (lane t)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ d.Ready f k c w n b t z := by
  subst ht
  have h' : Abs s d.gate (d.kept f c w n t) := h.sub keep
  cases d with
  | lift v =>
    obtain ⟨z,run,ready,hz⟩ := send (R := R) (M := M) (N := N) (v := Shuffle.accept₁)
      (a := 362) (pc := 2484) (k := Entry.coeff t) (F := (Draw.lift v).flags f w b) rfl rfl
      (by decide) (by decide) (by decide) hw (own_le _ f _) h' rfl rfl rfl rfl sent
    rw [flags_winner,bit_word] at hz
    exact ⟨z,run,ready,hz.sub fun r y hy => tail (B := 194)
      (fun e he => (Context.lift_regs e he).1) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hy⟩
  | digit i x hi hx =>
    obtain ⟨z,run,ready,hz⟩ := send (R := R) (M := M) (N := N) (v := Shuffle.accept₂)
      (a := 2570) (pc := 4948) (k := Entry.coeff t)
      (F := (Draw.digit i x hi hx).flags f w b) rfl rfl
      (by decide) (by decide) (by decide) hw (own_le _ f _) h' rfl rfl rfl rfl sent
    rw [flags_winner,bit_word] at hz
    exact ⟨z,run,ready,hz.sub fun r y hy => tail (B := 2399)
      (fun e he => (Context.digit_regs e he).1) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hy⟩

/-! ## The three paths -/

/-- A lane of a round whose winner `w` is accepted: the lane skips the tie
words and reaches the acceptance shuffle with the cursor `c+w+1`. -/
theorem quick (d : Draw) (_ : c+w < attempts) (hw : w < 8) (ht : Entry.coeff t = k)
    (h : d.Sent f c w t s) (verdict : Trial.verdict d.param (f w) = some true) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ d.Ready f k c w (c+w+1) true t z := by
  have code := codes_accept verdict
  have sent := (flags_accept code (lane t)).symm
  have lt : d.codes f w < 2^32 := by omega
  have ne : d.codes f w ≠ 2 := by omega
  cases d with
  | lift v =>
    have h : Abs s 413 ((Draw.lift v).bank f c w t) := h
    obtain ⟨a,run,ha⟩ := Tie.Guard.skip (R := R) (M := M) (N := N) (k := c+w+1)
      (Entry.code t) (Entry.window t) lt ne h rfl rfl
    obtain ⟨z,more,hz⟩ := land (R := R) (M := M) (N := N) (Draw.lift v) hw ht ha
      (hold (Draw.lift v) Tie.Guard.cursor.1 fun r h193 low _ _ =>
        Tie.Guard.direct_keep h193 (Nat.ne_of_lt low)) sent
    exact ⟨z,run.before more,hz⟩
  | digit i x hi hx =>
    have h : Abs s 2871 ((Draw.digit i x hi hx).bank f c w t) := h
    obtain ⟨a,run,ha⟩ := Tie.Guard.skip' (R := R) (M := M) (N := N) (k := c+w+1)
      (Entry.code t) (Entry.window t) lt ne h rfl rfl
    obtain ⟨z,more,hz⟩ := land (R := R) (M := M) (N := N) (Draw.digit i x hi hx) hw ht ha
      (hold (Draw.digit i x hi hx) Tie.Guard.cursor'.1 fun r h193 low _ _ =>
        Tie.Guard.direct'_keep h193 (Nat.ne_of_lt low)) sent
    exact ⟨z,run.before more,hz⟩

/-- A lane other than the winner `w` of a tied round with room for the tie
words: the lane reaches the acceptance shuffle with the cursor `c+w+1+3`.
The bit `b` is the one that the winner sends. -/
theorem lose (d : Draw) (b : Bool) (_ : c+w < attempts) (hw : w < 8)
    (ht : Entry.coeff t = k) (h : d.Sent f c w t s)
    (verdict : Trial.verdict d.param (f w) = none) (room : c+w+1+3 ≤ attempts)
    (ne : w ≠ lane t) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ d.Ready f k c w (c+w+1+3) b t z := by
  have code := codes_tie verdict
  have sent : d.own f (lane t) = d.flags f w b (lane t) := (flags_other ne).symm
  have hl : lane t < 2^32 := (Entry.lane_lt t).trans (by decide)
  cases d with
  | lift v =>
    have h : Abs s 413 ((Draw.lift v).bank f c w t) := h
    have test : look ((Draw.lift v).bank f c w t) 363 = some (u ((Draw.lift v).codes f w)) :=
      rfl
    rw [code] at test
    obtain ⟨a,run,ha⟩ := Tie.Guard.lose (R := R) (M := M) (N := N) (k := c+w+1) (w := w)
      (Entry.code t) (Entry.window t) room (by omega) hl ne h test rfl rfl rfl
    obtain ⟨z,more,hz⟩ := land (R := R) (M := M) (N := N) (Draw.lift v) hw ht ha
      (hold (Draw.lift v) Tie.Guard.cursor.2.2.1 fun r h193 low _ _ =>
        Tie.Guard.loser_keep h193 (.inl low)) sent
    exact ⟨z,run.before more,hz⟩
  | digit i x hi hx =>
    have h : Abs s 2871 ((Draw.digit i x hi hx).bank f c w t) := h
    have test : look ((Draw.digit i x hi hx).bank f c w t) 2571 =
        some (u ((Draw.digit i x hi hx).codes f w)) := rfl
    rw [code] at test
    obtain ⟨a,run,ha⟩ := Tie.Guard.lose' (R := R) (M := M) (N := N) (k := c+w+1) (w := w)
      (Entry.code t) (Entry.window t) room (by omega) hl ne h test rfl rfl rfl
    obtain ⟨z,more,hz⟩ := land (R := R) (M := M) (N := N) (Draw.digit i x hi hx) hw ht ha
      (hold (Draw.digit i x hi hx) Tie.Guard.cursor'.2.2.1 fun r h193 low h2288 h2315 =>
        Tie.Guard.loser'_keep h193 h2288 h2315 (.inl low)) sent
    exact ⟨z,run.before more,hz⟩

/-- A lane of a tied round without room for the tie words: the lane leaves
through the failure exit of its site. -/
theorem short (d : Draw) (hc : c+w < attempts) (_ : w < 8) (_ : Entry.coeff t = k)
    (h : d.Sent f c w t s) (verdict : Trial.verdict d.param (f w) = none)
    (far : attempts < c+w+1+3) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ d.End none t z := by
  have code := codes_tie verdict
  cases d with
  | lift v =>
    have h : Abs s 413 ((Draw.lift v).bank f c w t) := h
    have test : look ((Draw.lift v).bank f c w t) 363 = some (u ((Draw.lift v).codes f w)) :=
      rfl
    rw [code] at test
    obtain ⟨z,run,hz⟩ := Tie.Guard.overflow (R := R) (M := M) (N := N) (k := c+w+1)
      (Entry.code t) (Entry.window t) (by omega) far h test rfl
    exact ⟨z,run,hz.sub (Live.sub (by live))⟩
  | digit i x hi hx =>
    have h : Abs s 2871 ((Draw.digit i x hi hx).bank f c w t) := h
    have test : look ((Draw.digit i x hi hx).bank f c w t) 2571 =
        some (u ((Draw.digit i x hi hx).codes f w)) := rfl
    rw [code] at test
    obtain ⟨z,run,hz⟩ := Tie.Guard.overflow' (R := R) (M := M) (N := N) (k := c+w+1)
      (Entry.code t) (Entry.window t) (by omega) far h test rfl
    exact ⟨z,run,hz.sub (Live.sub (by live))⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling.Draw
