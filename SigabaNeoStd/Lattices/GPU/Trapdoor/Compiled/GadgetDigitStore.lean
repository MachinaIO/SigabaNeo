import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStageReady

/-!
# Only the leader writes an accepted digit

Extra rows count upward from the end of the minimal prefix, while
positional rows count downward. Both sites use the same byte
address and store the low word of the signed integer.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitStore
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4500000

open Entry (Params Id machine launch coeff lane rows Active)
open Row (word span word_fits)

variable {p : Params} {t : Id p} {s : Thread} {ρ : SymRegs} {R : WriteSet} {M N : Mem}
  {n i k v pc r : ℕ} {j : ℤ} {x y f : UInt64}

/-- The physical store of a word to `out->x`. -/
theorem holds (fit : p.out.Fits p.heap n) (admit : (launch p).Admits (kernel p.base p.width))
    (t : Id p) (hk : 8*k+8 ≤ n) (mem : p.out.initialized N 8 k v) :
    Store ((machine p).env t) N (.sp .global) 8 (addPtr p.out.addr (8*k)).toNat
      (u v).toNat (p.out.field 8 k) := by
  have lt : v < 2^64 := mem.1
  rw [toNat_ofNat_lt lt]
  refine Store.of_map (Buffer.address fit admit (Entry.globals (p := p)) (.inr rfl) hk t) ?_
    (fun _ => Iff.rfl) ?_
  · intro a b e
    exact Nat.add_left_cancel (Loc.heap.inj e).2
  · intro b hb
    rw [Nat.mod_eq_of_lt lt]
    exact mem.2 b hb

/-- One store of a register to a word of `out->x`. -/
theorem put {a : Src ℕ} {b : ℕ} (fit : p.out.Fits p.heap n)
    (admit : (launch p).Admits (kernel p.base p.width)) (hk : 8*k+8 ≤ n)
    (hi : (kernel p.base p.width).body[pc]? = some (none,.st .weak (.sp .global) 8 a [.reg b]))
    (ptr : src ρ a = some (addPtr p.out.addr (8*k))) (value : look ρ b = some (u v))
    (mem : p.out.initialized N 8 k v) (hs : Abs s pc ρ) :
    ∃ z, Lane (machine p) t R M N s z (p.out.field 8 k) ∧ Abs z (pc+1) ρ := by
  have hc : ((machine p).env t).code[s.pc]? =
      some (none,.st .weak (.sp .global) 8 a [.reg b]) := by
    rw [Entry.code t,hs.2.1]
    exact hi
  have hb : src ρ (.reg b) = some (u v) := value
  exact ⟨_,Lane.store hs.1 hc (src_ok hs (Entry.window t) ptr) (src_ok hs (Entry.window t) hb)
    (holds fit admit t hk mem),hs.1,congrArg (·+1) hs.2.1,hs.2.2⟩

theorem leaderWord (t : Id p) :
    (if (u (lane t)).toNat % 2^32 = (u 0).toNat % 2^32 then (0 : UInt64) else 1) =
      if lane t = 0 then 0 else 1 := by
  have := Entry.lane_lt t
  rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rfl

theorem rowAddress (t : Id p) (d : ℕ) :
    addPtr p.out.addr (8*(rows+coeff t))+u (8*(d*1024)) = addPtr p.out.addr (8*word t d) := by
  unfold addPtr
  rw [UInt64.add_assoc,← UInt64.ofNat_add]
  congr 2
  unfold word
  omega

def target (t : Id p) (i : ℕ) : WriteSet :=
  if lane t = 0 then p.out.field 8 (word t i) else blank

theorem address (t : Id p) (h : i < 2^22) :
    addPtr p.out.addr (8*(rows+coeff t)) + wide (shl32 (u i) (u 10)) (u 8) =
      addPtr p.out.addr (8*word t i) := by
  rw [Read.shiftWord h,stride (by omega) (by decide),rowAddress]

theorem save {d : LoopState} (extra : Bool) (fit : p.out.Fits p.heap (span p.width))
    (admit : (launch p).Admits (kernel p.base p.width)) (a : Active t)
    (hw : p.width ≤ 60) (hd : d.i < p.width) (hi : i < p.width)
    (idx : (if extra then Nat.clog p.base 2013265921+d.i else p.width-d.i) = i)
    (mem : lane t = 0 → p.out.initialized N 8 (word t i) (ofInt 64 j))
    (hs : Abs s (if extra then 2673 else 2629) (Context.done t d j k)) :
    ∃ z, Lane (machine p) t R M N s z (target t i) ∧
      Abs z (if extra then 2680 else 2636) (Context.done t d j k) := by
  let r := if extra then 2380 else 2355
  let dest := if extra then 2680 else 2636
  obtain ⟨y,l,hy⟩ := Entry.alu (t := t) (R := R) (M := M) (N := N)
    (pc := if extra then 2673 else 2629) (ρ := Context.done t d j k)
    (dst := r) (o := .setp .ne 32 true) (as := [.reg 128,.imm 0])
    (xs := [u (lane t),u 0]) (w := if lane t = 0 then 0 else 1)
    (by cases extra <;> rfl) rfl (congrArg some (leaderWord t)) hs
  have code : (kernel p.base p.width).body[(if extra then 2673 else 2629)+1]? =
      some (some (r,true),.bra dest) := by cases extra <;> rfl
  by_cases lead : lane t = 0
  · rw [target,ite_eq_left lead]
    rw [ite_eq_left lead] at hy
    obtain ⟨z,m,hz⟩ := fall (R := R) (M := M) (N := N) hy (Entry.code t) code (by rw [look,Nat.beq_refl]; rfl)
    have hd' := word_fits a hi (Nat.le_refl _)
    cases extra
    · change p.width-d.i = i at idx
      obtain ⟨u₁,o,hu⟩ := straight (R := R) (M := M) (N := N) hz (Entry.code t)
        (Entry.window t) 4 [] ((2359,addPtr p.out.addr (8*word t i))::Context.done t d j k) rfl
        ⟨congrArg some (by
          rw [Read.diffWord (by omega) hd.le,idx]
          exact address t (by omega)),by live⟩
      obtain ⟨z',v',hv⟩ := put (R := R) (M := M) (N := N) (t := t)
        (pc := 2635) (a := .disp 2359 64 0) (b := 236) fit admit hd' rfl rfl rfl (mem lead) hu
      exact ⟨z',l.before (m.before (o.before v')),hv.sub (Live.sub (by live))⟩
    · change Nat.clog p.base 2013265921+d.i = i at idx
      obtain ⟨u₁,o,hu⟩ := straight (R := R) (M := M) (N := N) hz (Entry.code t)
        (Entry.window t) 4 [] ((2384,addPtr p.out.addr (8*word t i))::Context.done t d j k) rfl
        ⟨congrArg some (by
          rw [Read.sumWord (by omega),idx]
          exact address t (by omega)),by live⟩
      obtain ⟨z',v',hv⟩ := put (R := R) (M := M) (N := N) (t := t)
        (pc := 2679) (a := .disp 2384 64 0) (b := 236) fit admit hd' rfl rfl rfl (mem lead) hu
      exact ⟨z',l.before (m.before (o.before v')),hv.sub (Live.sub (by live))⟩
  · rw [target,ite_eq_right lead]
    rw [ite_eq_right lead] at hy
    obtain ⟨z,m,hz⟩ := taken (R := R) (M := M) (N := N) (v := 1) hy (Entry.code t) code (by rw [look,Nat.beq_refl]; rfl)
      (by decide)
    refine ⟨z,l.before m,?_⟩
    cases extra <;> exact hz.sub (Live.sub (by live))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitStore
