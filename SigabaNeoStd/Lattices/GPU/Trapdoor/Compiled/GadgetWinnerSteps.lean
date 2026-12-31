import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetWinnerIndex
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteEntryRound

/-!
# Selecting the winning lane after a vote of `gadget_kernel`

A round of `GadgetStream::sample` votes, masks the ballot with the eight
lanes of the coefficient and either skips the group or prepares the
broadcast of the winning lane. The compiled body holds this code twice. A
`Site` names the registers and the two exits of one copy. Its ten
instructions are `Site.code`.

The steps read the ballot from register `vote`, the mask `255 << g` from
register 190, the position `g` of the group inside the warp from register
188, the round counter `k` from register 193 and the 64-bit candidate from
register `value`. They write the ten registers from `base`.

* A group without a vote takes the branch to `empty`. Only the masked
  ballot and its flag are written.
* Otherwise the lane reaches the instruction after the site with the offset
  `winner` of the first voting lane in register `base+4`, the next round
  counter `k+winner+1` in register `base+6`, the low and high words of the
  candidate in registers `base+7` and `base+8` and the shuffle control 6175
  in register `base+9`.

The ballot is any 64-bit word. Its bits outside the group do not matter.
The steps apply to any machine whose code holds the site, to any memory and
to any state that holds the operands. They write no memory, and every
register outside the ten written ones keeps the value listed before.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Winner
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec SigabaNeo.Lattices.GPU.Trapdoor
open White.Entry (look_skip)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {pc : ℕ} {ρ : SymRegs} {C : List PInstr} {g k r : ℕ} {v x : UInt64}

/-- One copy of the winner selection. -/
structure Site where
  /-- The instruction that masks the ballot. -/
  pc : ℕ
  /-- Destination of the branch of a group without a vote. -/
  empty : ℕ
  /-- Register of the ballot. -/
  vote : ℕ
  /-- Register of the 64-bit candidate. -/
  value : ℕ
  /-- First of the ten registers that the site writes. -/
  base : ℕ

namespace Site

/-- The ten instructions of a site. -/
def code (c : Site) : List PInstr :=
  [(none,.alu (.and 32) c.base [.reg c.vote,.reg 190]),
    (none,.alu (.setp .eq 32 true) (c.base+1) [.reg c.base,.imm 0]),
    (some (c.base+1,true),.bra c.empty),
    (none,.alu (.brev 32) (c.base+2) [.reg c.base]),
    (none,.alu (.bfind 32 false true) (c.base+3) [.reg (c.base+2)]),
    (none,.alu (.sub 32) (c.base+4) [.reg (c.base+3),.reg 188]),
    (none,.alu (.add 32) (c.base+5) [.reg 193,.reg (c.base+4)]),
    (none,.alu (.add 32) (c.base+6) [.reg (c.base+5),.imm 1]),
    (none,.unpack 32 [c.base+7,c.base+8] (.reg c.value)),
    (none,.alu .mov (c.base+9) [.imm 6175])]

/-- The code holds the site at its instruction. -/
def Code (c : Site) (C : List PInstr) : Prop := (C.drop c.pc).take 10 = c.code

/-- The site reads no register that it writes. -/
def Fresh (c : Site) : Prop :=
  ∀ r ∈ [c.vote,c.value,188,190,193], r < c.base ∨ c.base+9 < r

instance (c : Site) : Decidable c.Fresh := by
  unfold Fresh
  infer_instance

/-- The instruction after the site, reached with a winner. -/
def next (c : Site) := c.pc+10

/-- The registers that the site reads. -/
def operands (c : Site) (v : UInt64) (g k : ℕ) (x : UInt64) : SymRegs :=
  [(c.vote,v),(190,u (255*2^g)),(188,u g),(193,u k),(c.value,x)]

/-- The masked ballot and its zero flag `b`. -/
def tested (c : Site) (v : UInt64) (g : ℕ) (b : UInt64) : SymRegs :=
  [(c.base+1,b),(c.base,u (masked v.toNat g))]

/-- The ten registers of a site that found a winner. -/
def found (c : Site) (v : UInt64) (g k : ℕ) (x : UInt64) : SymRegs :=
  [(c.base+9,6175),(c.base+8,u (bits x.toNat 32 32)),(c.base+7,u (bits x.toNat 0 32)),
    (c.base+6,u (k+winner v.toNat g+1)),(c.base+5,u (k+winner v.toNat g)),
    (c.base+4,u (winner v.toNat g)),(c.base+3,u (g+winner v.toNat g)),
    (c.base+2,brev32 (u (masked v.toNat g))),(c.base+1,0),(c.base,u (masked v.toNat g))]

/-- The registers that the three index shuffles and the round update read
once lane `w` of the group wins. -/
def results (c : Site) (w k : ℕ) (x : UInt64) : SymRegs :=
  [(c.base+4,u w),(c.base+6,u (k+w+1)),
    (c.base+7,u (bits x.toNat 0 32)),(c.base+8,u (bits x.toNat 32 32)),(c.base+9,6175)]

end Site

variable {c : Site}

theorem Site.Code.line (h : c.Code C) {i : ℕ} (hi : i < 10) : C[c.pc+i]? = c.code[i]? := by
  rw [← h,List.getElem?_take_of_lt hi,List.getElem?_drop]

/-! ## Word arithmetic -/

private theorem look_head {a : ℕ} {y : UInt64} : look ((a,y) :: ρ) a = some y := by
  rw [look,Nat.beq_refl]
  rfl

/-- The 32-bit `and` with the mask of the group. -/
theorem maskedWord (v : UInt64) (hg : g+8 ≤ 32) :
    low32 (v &&& u (255*2^g)) = u (masked v.toNat g) := by
  have lt := mask_lt hg
  rw [low32,UInt64.toNat_and,← mask_eq,toNat_ofNat_lt (show Lanes.mask g < 2^64 by omega)]
  exact congrArg u (Nat.mod_eq_of_lt (masked_lt v.toNat hg))

/-- The zero test of the masked ballot. -/
theorem flagWord (v : UInt64) (hg : g+8 ≤ 32) :
    (if (u (masked v.toNat g)).toNat % 2^32 = (UInt64.ofNat 0).toNat % 2^32
      then (1 : UInt64) else 0) = if winner v.toNat g = 8 then 1 else 0 := by
  have lt := masked_lt v.toNat hg
  rw [toNat_ofNat_lt (show masked v.toNat g < 2^64 by omega),Nat.mod_eq_of_lt lt]
  change (if masked v.toNat g = 0 then (1 : UInt64) else 0) = _
  by_cases hz : masked v.toNat g = 0
  · rw [ite_eq_left hz,ite_eq_left (masked_eq_zero.mp hz)]
  · rw [ite_eq_right hz,ite_eq_right (fun h => hz (masked_eq_zero.mpr h))]

/-- `brev` and `bfind.shiftamt` on the word of a masked ballot with a winner. -/
theorem indexWord (v : UInt64) (hg : g+8 ≤ 32) (hw : winner v.toNat g < 8) :
    (AluOp.bfind 32 false true).apply [(brev32 (u (masked v.toNat g))).toNat] =
      (u (g+winner v.toNat g)).toNat := by
  have lt := masked_lt v.toNat hg
  have rev : (brev32 (u (masked v.toNat g))).toNat =
      (AluOp.brev 32).apply [masked v.toNat g] := by
    rw [brev32,toNat_ofNat_lt (lt_trans (ofBits_lt 32 _) (by decide)),
      toNat_ofNat_lt (show masked v.toNat g < 2^64 by omega)]
    rfl
  rw [rev,toNat_ofNat_lt (show g+winner v.toNat g < 2^64 by omega)]
  exact index_masked hg hw

private theorem diffWord {a b : ℕ} (ha : a+b < 2^32) : low32 (u (a+b) - u a) = u b := by
  rw [low32,UInt64.toNat_sub,toNat_ofNat_lt (show a+b < 2^64 by omega),
    toNat_ofNat_lt (show a < 2^64 by omega)]
  congr 1
  omega

private theorem sumWord {a b : ℕ} (h : a+b < 2^32) : low32 (u a + u b) = u (a+b) := by
  rw [← UInt64.ofNat_add,low32_ofNat h]

/-! ## Single instructions -/

private theorem aluOne {o : AluOp} {d : ℕ} {as : List (Src ℕ)} {xs : List UInt64} {y : UInt64}
    (h : Abs s pc ρ) (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (hi : C[pc]? = some (none,.alu o d as)) (hs : sources ρ as = some xs)
    (he : eval o xs = some y) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((d,y) :: ρ) := by
  obtain ⟨val,unspec,arity⟩ := eval_ok he
  obtain ⟨vals,len⟩ := sources_ok h hw hs
  exact aluStep h hc hi (len.trans arity) _ vals unspec y val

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

private theorem withZero {a : ℕ} {y : UInt64} (ha : look ρ a = some y) :
    sources ρ [.reg a,.imm 0] = some [y,UInt64.ofNat 0] := by
  rw [sources,reg ha]
  rfl

private theorem withOne {a : ℕ} {y : UInt64} (ha : look ρ a = some y) :
    sources ρ [.reg a,.imm 1] = some [y,UInt64.ofNat 1] := by
  rw [sources,reg ha]
  rfl

private theorem control : sources ρ [.imm 6175] = some [UInt64.ofNat 6175] := rfl

/-! ## Registers that a site keeps -/

theorem tested_keep {b : UInt64} (hr : r < c.base ∨ c.base+1 < r) :
    look (c.tested v g b ++ ρ) r = look ρ r := by
  simp only [Site.tested,List.cons_append,List.nil_append]
  rw [look_skip (by omega),look_skip (by omega)]

theorem found_keep (hr : r < c.base ∨ c.base+9 < r) :
    look (c.found v g k x ++ ρ) r = look ρ r := by
  simp only [Site.found,List.cons_append,List.nil_append]
  rw [look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega),
    look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega),
    look_skip (by omega),look_skip (by omega)]

/-- A site with a winner holds the operands of the shuffles and of the round update. -/
theorem found_results :
    Live (c.found v g k x ++ ρ) (c.results (winner v.toNat g) k x) := by
  simp only [Site.found,Site.results,Live,List.cons_append,List.nil_append]
  refine ⟨?_,?_,?_,?_,?_,trivial⟩
  · rw [look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega),
      look_skip (by omega)]
    exact look_head
  · rw [look_skip (by omega),look_skip (by omega),look_skip (by omega)]
    exact look_head
  · rw [look_skip (by omega),look_skip (by omega)]
    exact look_head
  · rw [look_skip (by omega)]
    exact look_head
  · exact look_head

/-! ## The steps of a site -/

/-- The first two instructions: the masked ballot and its zero flag. -/
theorem test (code : c.Code C) (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (hg : g+8 ≤ 32) (h : Abs s c.pc ρ) (live : Live ρ (c.operands v g k x)) :
    ∃ a, Lane P t R M N s a blank ∧
      Abs a (c.pc+2) (c.tested v g (if winner v.toNat g = 8 then 1 else 0) ++ ρ) := by
  obtain ⟨hV,hm,-⟩ := live
  have e₀ : eval (.and 32) [v,u (255*2^g)] = some (u (masked v.toNat g)) :=
    congrArg some (maskedWord v hg)
  obtain ⟨a,first,ha⟩ := aluOne (R := R) (M := M) (N := N) h hc hw
    ((code.line (i := 0) (by decide)).trans rfl) (two hV hm) e₀
  have e₁ : eval (.setp .eq 32 true) [u (masked v.toNat g),UInt64.ofNat 0] =
      some (if winner v.toNat g = 8 then 1 else 0) := congrArg some (flagWord v hg)
  obtain ⟨b,second,hb⟩ := aluOne (R := R) (M := M) (N := N) ha hc hw
    ((code.line (i := 1) (by decide)).trans rfl) (withZero look_head) e₁
  exact ⟨b,first.before second,hb⟩

/-- A group without a vote: the lane takes the branch to `empty`. -/
theorem skip (code : c.Code C) (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (hg : g+8 ≤ 32) (h : Abs s c.pc ρ) (live : Live ρ (c.operands v g k x))
    (none : winner v.toNat g = 8) :
    ∃ y, Lane P t R M N s y blank ∧ Abs y c.empty (c.tested v g 1 ++ ρ) := by
  obtain ⟨a,first,ha⟩ := test (R := R) (M := M) (N := N) code hc hw hg h live
  rw [ite_eq_left none] at ha
  obtain ⟨y,jump,hy⟩ := taken (P := P) (t := t) (R := R) (M := M) (N := N) (v := 1) ha hc
    (dest := c.empty) (p := c.base+1) ((code.line (i := 2) (by decide)).trans rfl)
    look_head (by decide)
  exact ⟨y,first.before jump,hy⟩

/-- A group with a vote: the lane falls through the branch and prepares the
broadcast of the winning lane. -/
theorem pick (code : c.Code C) (fresh : c.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (hg : g+8 ≤ 32) (hk : k+8 < 2^32) (h : Abs s c.pc ρ)
    (live : Live ρ (c.operands v g k x)) (some : winner v.toNat g < 8) :
    ∃ y, Lane P t R M N s y blank ∧ Abs y c.next (c.found v g k x ++ ρ) := by
  have fx := fresh c.value (by simp)
  have f188 := fresh 188 (by simp)
  have f193 := fresh 193 (by simp)
  obtain ⟨a,first,ha⟩ := test (R := R) (M := M) (N := N) code hc hw hg h live
  obtain ⟨-,-,hG,hK,hX,-⟩ := live
  rw [ite_eq_right (show ¬winner v.toNat g = 8 by omega)] at ha
  obtain ⟨b,stay,hb⟩ := fall (P := P) (t := t) (R := R) (M := M) (N := N) ha hc
    (dest := c.empty) (p := c.base+1) ((code.line (i := 2) (by decide)).trans rfl) look_head
  simp only [Site.tested,List.cons_append,List.nil_append] at hb
  -- `brev`
  obtain ⟨d,rev,hd⟩ := aluOne (R := R) (M := M) (N := N) hb hc hw
    (o := .brev 32) (xs := [u (masked v.toNat g)]) (y := brev32 (u (masked v.toNat g)))
    ((code.line (i := 3) (by decide)).trans rfl)
    (one (by rw [look_skip (by omega)]; exact look_head)) rfl
  -- `bfind.shiftamt`
  obtain ⟨e,find,he⟩ := aluStep (R := R) (M := M) (N := N) hd hc
    ((code.line (i := 4) (by decide)).trans rfl) rfl _
    (sources_ok hd hw (one look_head)).1 rfl (u (g+winner v.toNat g)) (indexWord v hg some)
  -- the winner and the next round counter
  have e₅ : eval (.sub 32) [u (g+winner v.toNat g),u g] = .some (u (winner v.toNat g)) :=
    congrArg _ (diffWord (by omega))
  obtain ⟨f,diff,hf⟩ := aluOne (R := R) (M := M) (N := N) he hc hw
    ((code.line (i := 5) (by decide)).trans rfl)
    (two look_head (by
      rw [look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega)]
      exact hG)) e₅
  have e₆ : eval (.add 32) [u k,u (winner v.toNat g)] = .some (u (k+winner v.toNat g)) :=
    congrArg _ (sumWord (by omega))
  obtain ⟨i,sum,hi⟩ := aluOne (R := R) (M := M) (N := N) hf hc hw
    ((code.line (i := 6) (by decide)).trans rfl)
    (two (by
      rw [look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega),
        look_skip (by omega)]
      exact hK) look_head) e₆
  have e₇ : eval (.add 32) [u (k+winner v.toNat g),UInt64.ofNat 1] =
      .some (u (k+winner v.toNat g+1)) := congrArg _ (sumWord (by omega))
  obtain ⟨j,succ,hj⟩ := aluOne (R := R) (M := M) (N := N) hi hc hw
    ((code.line (i := 7) (by decide)).trans rfl) (withOne look_head) e₇
  -- the two words of the candidate and the shuffle control
  obtain ⟨l,split,hl⟩ := unpack32 (R := R) (M := M) (N := N) (x := x) hj hc
    ((code.line (i := 8) (by decide)).trans rfl) (by
      rw [look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega),
        look_skip (by omega),look_skip (by omega),look_skip (by omega)]
      exact hX)
  obtain ⟨y,last,hy⟩ := aluOne (R := R) (M := M) (N := N) hl hc hw
    (o := .mov) (xs := [UInt64.ofNat 6175]) (y := UInt64.ofNat 6175)
    ((code.line (i := 9) (by decide)).trans rfl) control rfl
  exact ⟨y,first.before (stay.before (rev.before (find.before (diff.before (sum.before
    (succ.before (split.before last))))))),hy⟩

/-- The whole site. The lane ends at `empty` exactly when no lane of the
group votes. Otherwise it ends at the instruction after the site and holds
the winner, the next round counter, the two words of the candidate and the
shuffle control. Every register outside the ten written ones keeps the value
listed before. -/
theorem select (code : c.Code C) (fresh : c.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (hg : g+8 ≤ 32) (hk : k+8 < 2^32) (h : Abs s c.pc ρ)
    (live : Live ρ (c.operands v g k x)) :
    ∃ y σ, Lane P t R M N s y blank ∧
      Abs y (if winner v.toNat g = 8 then c.empty else c.next) σ ∧
      (winner v.toNat g < 8 → Live σ (c.results (winner v.toNat g) k x)) ∧
      ∀ r, r < c.base ∨ c.base+9 < r → look σ r = look ρ r := by
  by_cases none : winner v.toNat g = 8
  · obtain ⟨y,run,hy⟩ := skip (R := R) (M := M) (N := N) code hc hw hg h live none
    refine ⟨y,c.tested v g 1 ++ ρ,run,?_,fun lt => absurd none (by omega),
      fun r hr => tested_keep (by omega)⟩
    rw [ite_eq_left none]
    exact hy
  · have lt : winner v.toNat g < 8 := by
      have le := winner_le v.toNat g
      omega
    obtain ⟨y,run,hy⟩ := pick (R := R) (M := M) (N := N) code fresh hc hw hg hk h live lt
    refine ⟨y,c.found v g k x ++ ρ,run,?_,fun _ => found_results,fun r hr => found_keep hr⟩
    rw [ite_eq_right none]
    exact hy

/-! ## Ballots of a meeting -/

/-- The register of a ballot holds the ballot itself. -/
theorem vote_toNat (i : Offers) : (u (voteOf .ballot i)).toNat = voteOf .ballot i :=
  toNat_ofNat_lt ((vote_lt i).trans (by decide))

/-- A ballot register that holds the word of `V` selects the winner of `V`. -/
theorem winner_word (V : ℕ) (hg : g+8 ≤ 32) : winner (u V).toNat g = winner V g := by
  rw [UInt64.toNat_ofNat']
  exact winner_mod V (by omega)

theorem masked_word (V : ℕ) (hg : g+8 ≤ 32) : masked (u V).toNat g = masked V g := by
  rw [UInt64.toNat_ofNat']
  exact masked_mod V (by omega)

/-- The whole site on a ballot register that holds the word of `V`. This
covers `voteOf .ballot` of a meeting and `Lanes.ballot`. -/
theorem select_word (V : ℕ) (code : c.Code C) (fresh : c.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (hg : g+8 ≤ 32) (hk : k+8 < 2^32) (h : Abs s c.pc ρ)
    (live : Live ρ (c.operands (u V) g k x)) :
    ∃ y σ, Lane P t R M N s y blank ∧
      Abs y (if winner V g = 8 then c.empty else c.next) σ ∧
      (winner V g < 8 → Live σ (c.results (winner V g) k x)) ∧
      ∀ r, r < c.base ∨ c.base+9 < r → look σ r = look ρ r := by
  have run := select (R := R) (M := M) (N := N) code fresh hc hw hg hk h live
  rw [winner_word V hg] at run
  exact run

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Winner
