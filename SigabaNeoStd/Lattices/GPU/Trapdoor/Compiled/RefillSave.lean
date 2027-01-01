import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillLayout

/-!
# Instructions 4066 to 4109 of decision_refill_kernel

Instruction and register numbers are those of base two. `Shape.pc` and
`Shape.reg` give the positions of the other shape.

Every comparison path of the second decision joins at instruction 4066 with
the comparison code in register 846. Instructions 4066 to 4075 translate the
code into `Proposal::status` and leave through the exit at 4110 unless the
code reports a tie. Instructions 4076 to 4078 test the round. Only round zero
copies the three coin words at instructions 4079 to 4088, in place because the
launch passes `Work::comparison` as the coin pointer. Instructions 4089 to
4109 store the eleven words of the sum and the eight words of the bound.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Save
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open DecisionFirst (Request statusOf)
open DecisionFirst.Save (saved)
open WorkLayout

set_option maxRecDepth 64000
set_option maxHeartbeats 3300000

/-- The launch facts used after the comparison: the proposal and the workspace
are live allocations in different slots. -/
structure Ready (σ : Shape) (base w : ℕ) (key draw work : Buffer) (k : ℕ) (heap : List Alloc) :
    Prop where
  width : w ≤ 60
  admit : (launch base w key draw work k heap).Admits (σ.kernel base w)
  proposal : draw.Fits heap (4*drawStatus w+4)
  target : work.Fits heap (4*(sumIndex base w+19)+4)
  separate : draw.slot ≠ work.slot
  round : k ≤ 224

variable {σ : Shape} {base w : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc}
  {a : Request} {t : Id}
  {x y i j code : ℕ} {p q e : UInt64} {v : ℕ → UInt64} {s : Thread} {M : Mem} {l : Loc}

/-- The nineteen registers stored on a tie: registers 22 down to 12 hold the sum
and the remaining eight hold the bound. -/
def held (σ : Shape) (v : ℕ → UInt64) : SymRegs :=
  [(22,v 0),(21,v 1),(20,v 2),(19,v 3),(18,v 4),(17,v 5),(16,v 6),(15,v 7),(14,v 8),
    (13,v 9),(12,v 10),(σ.reg 594,v 11),(σ.reg 597,v 12),(σ.reg 600,v 13),(σ.reg 603,v 14),
    (σ.reg 606,v 15),(σ.reg 609,v 16),(σ.reg 612,v 17),(σ.reg 617,v 18)]

/-- Registers at the join: the comparison code and the words to save. -/
def joined (σ : Shape) (code : ℕ) (v : ℕ → UInt64) : SymRegs :=
  (σ.reg 846,u code)::held σ v

/-- The low 32 bits of each stored register agree with the saved request. -/
def Holds (v : ℕ → UInt64) (x y : ℕ) (p q e : UInt64) :=
  ∀ i < 19, (v i).toNat % 2^32 = ((saved x y p q e).getD i 0).toNat % 2^32

/-- The parameter table of the start memory is the launched one. -/
def Launched (σ : Shape) (base w : ℕ) (key draw work : Buffer) (k : ℕ) (heap : List Alloc)
    (M : Mem) :=
  ∀ l, argsOnly l → (σ.machine base w key draw work k heap).init l = M l

/-- The three words of `Work::comparison`. -/
def coinWrites (base w : ℕ) (work : Buffer) : List WriteSet :=
  [work.field 8 (coinIndex base w+0),work.field 8 (coinIndex base w+1),
    work.field 8 (coinIndex base w+2)]

/-- The nineteen words of `Work::sum` and `Work::bound`. -/
def wordWrites (base w : ℕ) (work : Buffer) : List WriteSet :=
  [work.field 4 (sumIndex base w+0),work.field 4 (sumIndex base w+1),
    work.field 4 (sumIndex base w+2),work.field 4 (sumIndex base w+3),
    work.field 4 (sumIndex base w+4),work.field 4 (sumIndex base w+5),
    work.field 4 (sumIndex base w+6),work.field 4 (sumIndex base w+7),
    work.field 4 (sumIndex base w+8),work.field 4 (sumIndex base w+9),
    work.field 4 (sumIndex base w+10),work.field 4 (sumIndex base w+11),
    work.field 4 (sumIndex base w+12),work.field 4 (sumIndex base w+13),
    work.field 4 (sumIndex base w+14),work.field 4 (sumIndex base w+15),
    work.field 4 (sumIndex base w+16),work.field 4 (sumIndex base w+17),
    work.field 4 (sumIndex base w+18)]

theorem coinWrites_iff (base w : ℕ) (work : Buffer) (l : Loc) :
    written (coinWrites base w work) l ↔ coinBytes base w work l := by
  rw [DecisionFirst.Save.written_iff,
    show coinWrites base w work = (List.range 3).map (fun i => work.field 8 (coinIndex base w+i))
        from rfl]
  simp only [List.mem_map,List.mem_range,coinBytes]
  exact ⟨fun ⟨_,⟨i,hi,e⟩,h⟩ => ⟨i,hi,e ▸ h⟩,fun ⟨i,hi,h⟩ => ⟨_,⟨i,hi,rfl⟩,h⟩⟩

theorem wordWrites_iff (base w : ℕ) (work : Buffer) (l : Loc) :
    written (wordWrites base w work) l ↔ wordBytes base w work l := by
  rw [DecisionFirst.Save.written_iff,
    show wordWrites base w work = (List.range 19).map (fun i => work.field 4 (sumIndex base w+i))
        from rfl]
  simp only [List.mem_map,List.mem_range,wordBytes]
  exact ⟨fun ⟨_,⟨i,hi,e⟩,h⟩ => ⟨i,hi,e ▸ h⟩,fun ⟨i,hi,h⟩ => ⟨_,⟨i,hi,rfl⟩,h⟩⟩

theorem coinBytes_writes (h : coinBytes base w work l) : request base w work l := .inl h

theorem wordBytes_writes (h : wordBytes base w work l) : request base w work l := .inr h

theorem coinBytes_args (h : coinBytes base w work l) : ¬argsOnly l := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  exact id

theorem wordBytes_args (h : wordBytes base w work l) : ¬argsOnly l := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  exact id

/-- A coin word and a 32-bit word of the sum or the bound share no byte. -/
theorem wordBytes_coin (h : wordBytes base w work l) : ¬coinBytes base w work l := by
  obtain ⟨i,hi,b,hb,rfl⟩ := h
  rintro ⟨j,hj,c,hc,r⟩
  have := (Loc.heap.inj r).2
  unfold sumIndex at this
  omega

theorem coins_separate (base w : ℕ) (work : Buffer) : separate (coinWrites base w work) := by
  have apart {i j : ℕ} (ne : i ≠ j) (l : Loc) (a : work.field 8 i l) (b : work.field 8 j l) :
      False := ne (Buffer.unique a b)
  refine ⟨?_,?_,?_,trivial⟩
  · rintro l a (b|b|b)
    · exact apart (by omega) l a b
    · exact apart (by omega) l a b
    · exact b
  · rintro l a (b|b)
    · exact apart (by omega) l a b
    · exact b
  · exact fun _ _ b => b

/-! ## Memory certificates of the refill launch -/

theorem code_eq (σ : Shape) (base w : ℕ) (key draw work : Buffer) (k : ℕ) (heap : List Alloc)
    (t : Id) :
    ((σ.machine base w key draw work k heap).env t).code = (σ.kernel base w).body := rfl

theorem window_eq (σ : Shape) (base w : ℕ) (key draw work : Buffer) (k : ℕ) (heap : List Alloc)
    (t : Id) :
    ((σ.machine base w key draw work k heap).env t).window = 0 :=
  window (args := args base w key draw work k) (heap := heap) (σ.kernel base w) t

/-- The pointer arguments of the proposal, the workspace and the coin. -/
theorem param (h : Ready σ base w key draw work k heap)
    (hm : Launched σ base w key draw work k heap M) (t : Id)
    (hi : i < 4) (pos : 0 < i) :
    Load ((σ.machine base w key draw work k heap).env t) argsOnly M (.sp .param) 8 (262144*(i+1))
      (u (bufferAt key draw work (coins base w work) i).addr).toNat := by
  have hd : (bufferAt key draw work (coins base w work) i).addr < 2^64 := by
    obtain rfl|rfl|rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · exact h.proposal.ptr h.admit (by omega)
    · exact h.target.ptr h.admit (by omega)
    · exact (coinFits h.target).ptr h.admit (by decide)
  exact (σ.readArg base w key draw work k heap t hi hd).transport (fun _ => id) hm

/-- The round argument. -/
theorem round (h : Ready σ base w key draw work k heap)
    (hm : Launched σ base w key draw work k heap M) (t : Id) :
    Load ((σ.machine base w key draw work k heap).env t) argsOnly M (.sp .param) 4 1310720
        (u k).toNat :=
  (σ.readRound base w key draw work heap t h.round).transport (fun _ => id) hm

/-- A store of a 32-bit value into `Proposal::status`. -/
theorem putStatus (h : Ready σ base w key draw work k heap) (t : Id) (n : ℕ) (hn : n < 2^32) :
    Store ((σ.machine base w key draw work k heap).env t) (draw.image 4 fun _ => n) (.sp .global) 4
      (u draw.addr + u (4*drawStatus w)).toNat (u n).toNat (draw.field 4 (drawStatus w)) := by
  rw [toNat_ofNat_lt (by omega)]
  have hd : ((σ.kernel base w).vars 0).vars.filter (·.space == .global) = [] := by
    cases σ <;> rfl
  exact Buffer.store (i := drawStatus w) h.proposal h.admit hd (.inl rfl) (by omega) t
    (fun _ => n)

/-- The store of register `i` of the nineteen into `Work::sum` or `Work::bound`. -/
theorem putWord {d : KDecoded} {args : List ℕ}
    (target : work.Fits heap (4*(sumIndex base w+19)+4))
    (admit : (grid 1 1 args heap).Admits d)
    (hd : (d.vars 0).vars.filter (·.space == .global) = []) (t : Id) {r : UInt64} (hi : i < 19)
    (hv : r.toNat % 2^32 = ((saved x y p q e).getD i 0).toNat % 2^32) :
    Store (((grid 1 1 args heap).prog d).env t) (final base w work a x y p q e)
      (.sp .global) 4 (off (u work.addr) (4*(sumIndex base w+i))).toNat r.toNat
      (work.field 4 (sumIndex base w+i)) := by
  rw [off_eq]
  refine Store.of_map (Buffer.address target admit hd (.inl rfl)
    (by omega) t) ?_ (fun _ => Iff.rfl) ?_
  · intro a b r
    exact Nat.add_left_cancel (Loc.heap.inj r).2
  · intro j hj
    change _ = Val.num (bits (r.toNat % 2^32) (8*j) 8)
    rw [hv]
    exact atWord hi hj

/-- The store of coin word `i` back into `Work::comparison`. -/
theorem putCoin {d : KDecoded} {args : List ℕ}
    (target : work.Fits heap (4*(sumIndex base w+19)+4))
    (admit : (grid 1 1 args heap).Admits d)
    (hd : (d.vars 0).vars.filter (·.space == .global) = []) (t : Id) (hi : i < 3) :
    Store (((grid 1 1 args heap).prog d).env t) (final base w work a x y p q e)
      (.sp .global) 8 (off (u work.addr) (8*(coinIndex base w+i))).toNat (u (a.word i)).toNat
      (work.field 8 (coinIndex base w+i)) := by
  rw [off_eq]
  refine Store.of_map (Buffer.address target admit hd (.inr rfl)
    (by unfold sumIndex at *; omega) t) ?_ (fun _ => Iff.rfl) ?_
  · intro a b r
    exact Nat.add_left_cancel (Loc.heap.inj r).2
  · intro j hj
    rw [toNat_ofNat_lt (a.fits i),Nat.mod_eq_of_lt (a.fits i)]
    exact atCoin hi hj

/-- The retained coin, read through the fourth argument of the launch. -/
def Retained (base w : ℕ) (work : Buffer) (M : Mem) (a : Request) :=
  ∀ i < 3, (coins base w work).initialized M 8 i (a.word i)

/-- The load of coin word `i`, reading only the bytes it is about to overwrite. -/
theorem getCoin (h : Ready σ base w key draw work k heap) (t : Id) (hi : i < 3)
    (old : Retained base w work M a) {R : WriteSet}
        (hr : ∀ l, work.field 8 (coinIndex base w+i) l → R l) :
    Load ((σ.machine base w key draw work k heap).env t) R M (.sp .global) 8
      (addPtr (coins base w work).addr (8*i)).toNat (u (a.word i)).toNat := by
  rw [toNat_ofNat_lt (a.fits i)]
  have hd : ((σ.kernel base w).vars 0).vars.filter (·.space == .global) = [] := by
    cases σ <;> rfl
  refine Load.of_map (Buffer.address (coinFits h.target) h.admit hd (.inr rfl) (by omega) t)
    (fun j hj => hr _ ⟨j,hj,?_⟩) (old i hi).1 (old i hi).2
  exact congrArg (Loc.heap work.slot) (by simp only [coins]; omega)

/-! ## The status and its branch -/

/-- Instructions 4066 to 4074 store the status and leave the branch flag in
register 3660. -/
theorem statusStore (h : Ready σ base w key draw work k heap)
    (hm : Launched σ base w key draw work k heap M)
    (hc : code ≤ 2) (hs : Abs s (σ.pc 4066) (joined σ code v)) :
    ∃ b, Lane (σ.machine base w key draw work k heap) t argsOnly M
        (draw.image 4 fun _ => statusOf code) s b (written [draw.field 4 (drawStatus w)]) ∧
      Abs b (σ.pc 4075) ((σ.reg 3660,if code = 2 then 0 else 1)::held σ v) := by
  have arg := param h hm t (i := 1) (by decide) (by decide)
  have fit : 4*drawStatus w < 2^64 := by
    have := h.width
    unfold drawStatus imageIndex
    omega
  obtain rfl|rfl|rfl : code = 0 ∨ code = 1 ∨ code = 2 := by omega
  all_goals
    shapes σ <;>
    exact Block.block (R := argsOnly) (M := M) hs (code_eq σ base w key draw work k heap t)
      (window_eq σ base w key draw work k heap t) 9 [u draw.addr] [draw.field 4 (drawStatus w)] _
          rfl
      (fun l r => r.elim (field_args l) fun b => b.elim)
      ⟨arg,Immediate.add (k := 4*drawStatus w) fit rfl
        ⟨putStatus h t _ (by decide),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
          rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

/-- Instructions 4066 to 4075. The lane writes the status of the comparison code and
continues at instruction 4076 only on a tie. -/
theorem statusRun (h : Ready σ base w key draw work k heap)
    (hm : Launched σ base w key draw work k heap M)
    (hc : code ≤ 2) (hs : Abs s (σ.pc 4066) (joined σ code v)) :
    ∃ z, Lane (σ.machine base w key draw work k heap) t argsOnly M
        (draw.image 4 fun _ => statusOf code) s z (draw.field 4 (drawStatus w)) ∧
      Abs z (if code = 2 then σ.pc 4076 else σ.pc 4110) (held σ v) := by
  shapes σ <;>
  · have body := code_eq σ base w key draw work k heap t
    obtain ⟨b,wr,hb⟩ := statusStore (t := t) h hm hc hs
    simp only [written,blank,or_false] at wr
    by_cases last : code = 2
    · rw [ite_eq_left last] at hb ⊢
      obtain ⟨z,jump,hz⟩ := fall (R := argsOnly) (M := M)
        (N := draw.image 4 fun _ => statusOf code) hb body (dest := σ.pc 4110) rfl rfl
      exact ⟨z,wr.after jump field_args,hz.tail rfl⟩
    · rw [ite_eq_right last] at hb ⊢
      obtain ⟨z,jump,hz⟩ := taken (R := argsOnly) (M := M)
        (N := draw.image 4 fun _ => statusOf code) (v := 1) hb body (dest := σ.pc 4110) rfl rfl
        (by decide)
      exact ⟨z,wr.after jump field_args,hz.tail rfl⟩

/-! ## The saved request -/

/-- Instructions 4076 to 4078. Only round zero continues at the coin copy. -/
theorem roundTest (h : Ready σ base w key draw work k heap)
    (hm : Launched σ base w key draw work k heap M)
    (N : Mem) (hs : Abs s (σ.pc 4076) (held σ v)) :
    ∃ z, Lane (σ.machine base w key draw work k heap) t argsOnly M N s z blank ∧
      Abs z (if k = 0 then σ.pc 4079 else σ.pc 4089) (held σ v) := by
  shapes σ <;>
  · have body := code_eq σ base w key draw work k heap t
    have hk : k < 2^32 := lt_of_le_of_lt h.round (by decide)
    have flag : (if (u k).toNat % 2^32 = (UInt64.ofNat 0).toNat % 2^32 then (0:UInt64) else 1) =
        if k = 0 then 0 else 1 := by
      rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt hk]
      rfl
    obtain ⟨b,test,hb⟩ := straight (R := argsOnly) (M := M) (N := N) hs body
      (window_eq σ base w key draw work k heap t) 2 [u k]
          ((σ.reg 3662,if k = 0 then 0 else 1)::held σ v) rfl
      ⟨round h hm t,congrArg some flag,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
        rfl,rfl,rfl,rfl,rfl,trivial⟩
    by_cases zero : k = 0
    · rw [ite_eq_left zero] at hb ⊢
      obtain ⟨z,jump,hz⟩ := fall (R := argsOnly) (M := M) (N := N) hb body (dest := σ.pc 4089) rfl
          rfl
      exact ⟨z,test.before jump,hz.tail rfl⟩
    · rw [ite_eq_right zero] at hb ⊢
      obtain ⟨z,jump,hz⟩ := taken (R := argsOnly) (M := M) (N := N) (v := 1) hb body
        (dest := σ.pc 4089) rfl rfl (by decide)
      exact ⟨z,test.before jump,hz.tail rfl⟩

/-- Instructions 4079 to 4088. Round zero copies the three coin words onto
themselves, reading each word before its own store. -/
theorem coinRun (h : Ready σ base w key draw work k heap)
    (hm : Launched σ base w key draw work k heap M)
    (old : Retained base w work M a) (hs : Abs s (σ.pc 4079) (held σ v)) :
    ∃ z, Lane (σ.machine base w key draw work k heap) t
        (fun l => argsOnly l ∨ coinBytes base w work l) M
        (final base w work a x y p q e) s z (coinBytes base w work) ∧
      Abs z (σ.pc 4089) (held σ v) := by
  shapes σ <;>
  · have first : ∀ {R : WriteSet}, (∀ l, work.field 8 (coinIndex base w+0) l → R l) →
        Load ((σ.machine base w key draw work k heap).env t) R M (.sp .global) 8
          (u (coins base w work).addr).toNat (u (a.word 0)).toNat := by
      intro R hr
      have r := getCoin h t (i := 0) (by decide) old hr
      rw [addPtr,show u (8*0) = (0:UInt64) from rfl,UInt64.add_zero] at r
      exact r
    obtain ⟨z,run,hz⟩ := Block.overwrite (R := argsOnly) (M := M)
        (N := final base w work a x y p q e)
      hs (code_eq σ base w key draw work k heap t) (window_eq σ base w key draw work k heap t) 10
      [u work.addr,u (coins base w work).addr,u (a.word 0),u (a.word 1),u (a.word 2)]
          (coinWrites base w work)
      (held σ v) rfl
      (fun l r => coinBytes_args ((coinWrites_iff base w work l).1 r)) (coins_separate base w work)
      ⟨(param h hm t (i := 2) (by decide) (by decide)).transport (fun _ => .inl) (fun _ _ => rfl),
        (param h hm t (i := 3) (by decide) (by decide)).transport (fun _ => .inl) (fun _ _ => rfl),
        first (fun _ r => .inr (.inl r)),putCoin h.target h.admit rfl t (i := 0) (by decide),
        getCoin h t (i := 1) (by decide) old (fun _ r => .inr (.inl r)),
        putCoin h.target h.admit rfl t (i := 1) (by decide),
        getCoin h t (i := 2) (by decide) old (fun _ r => .inr (.inl r)),
        putCoin h.target h.admit rfl t (i := 2) (by decide),
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    have same : written (coinWrites base w work) = coinBytes base w work :=
      funext fun l => propext (coinWrites_iff base w work l)
    rw [same] at run
    exact ⟨z,run,hz⟩

/-- Instructions 4089 to 4109 store the sum and the bound and reach the exit. -/
theorem wordRun (h : Ready σ base w key draw work k heap)
    (hm : Launched σ base w key draw work k heap M)
    (hv : Holds v x y p q e) (hs : Abs s (σ.pc 4089) (held σ v)) :
    ∃ z, Lane (σ.machine base w key draw work k heap) t argsOnly M (final base w work a x y p q e) s
        z
        (wordBytes base w work) ∧
      Abs z (σ.pc 4110) [] := by
  shapes σ <;>
  · obtain ⟨z,run,hz⟩ := Block.block (R := argsOnly) (M := M) (N := final base w work a x y p q e)
      hs (code_eq σ base w key draw work k heap t) (window_eq σ base w key draw work k heap t) 21
      [u work.addr] (wordWrites base w work) [] rfl
      (fun l r => wordBytes_args ((wordWrites_iff base w work l).1 r))
      ⟨param h hm t (i := 2) (by decide) (by decide),
        putWord h.target h.admit rfl t (i := 0) (by decide) (hv 0 (by decide)),
        putWord h.target h.admit rfl t (i := 1) (by decide) (hv 1 (by decide)),
        putWord h.target h.admit rfl t (i := 2) (by decide) (hv 2 (by decide)),
        putWord h.target h.admit rfl t (i := 3) (by decide) (hv 3 (by decide)),
        putWord h.target h.admit rfl t (i := 4) (by decide) (hv 4 (by decide)),
        putWord h.target h.admit rfl t (i := 5) (by decide) (hv 5 (by decide)),
        putWord h.target h.admit rfl t (i := 6) (by decide) (hv 6 (by decide)),
        putWord h.target h.admit rfl t (i := 7) (by decide) (hv 7 (by decide)),
        putWord h.target h.admit rfl t (i := 8) (by decide) (hv 8 (by decide)),
        putWord h.target h.admit rfl t (i := 9) (by decide) (hv 9 (by decide)),
        putWord h.target h.admit rfl t (i := 10) (by decide) (hv 10 (by decide)),
        putWord h.target h.admit rfl t (i := 11) (by decide) (hv 11 (by decide)),
        putWord h.target h.admit rfl t (i := 12) (by decide) (hv 12 (by decide)),
        putWord h.target h.admit rfl t (i := 13) (by decide) (hv 13 (by decide)),
        putWord h.target h.admit rfl t (i := 14) (by decide) (hv 14 (by decide)),
        putWord h.target h.admit rfl t (i := 15) (by decide) (hv 15 (by decide)),
        putWord h.target h.admit rfl t (i := 16) (by decide) (hv 16 (by decide)),
        putWord h.target h.admit rfl t (i := 17) (by decide) (hv 17 (by decide)),
        putWord h.target h.admit rfl t (i := 18) (by decide) (hv 18 (by decide)),trivial⟩
    have same : written (wordWrites base w work) = wordBytes base w work :=
      funext fun l => propext (wordWrites_iff base w work l)
    rw [same] at run
    exact ⟨z,run,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Save
