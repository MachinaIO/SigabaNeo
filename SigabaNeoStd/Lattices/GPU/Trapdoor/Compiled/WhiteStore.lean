import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteCompact

/-!
# The store, counter updates and three exits after the acceptance ballot
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Round
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Entry (Params Id machine lane)

variable {p : Params} {a : Round p} {t : Id p} {s z : Thread} {M N : Mem}
  {R : WriteSet} {out : ℕ → ℤ}

/-- The common exit of all lanes of this warp, including lanes with no store. -/
def Continue (a : Round p) (t : Id p) (z : Thread) :=
  if 128 ≤ a.count then z.fault = false ∧ z.pc = 2256
  else if a.index+1 < 24 then Abs z 25 (a.next.regs t)
  else Abs z 2239 (Overflow.arrived t a.count)

theorem Holds.advance (h : a.Holds t s)
    (keep : ∀ i < 24, z.regs i = s.regs i) (fit : a.spent ≤ 24)
    (short : a.count ≤ 127) (iter : a.index < 24)
    (made : z.regs 26 = some a.count) (step : z.regs 24 = some (a.index+1))
    (used : z.regs 25 = some a.spent) : a.next.Holds t z := by
  intro r v e
  change look ((24,u (a.index+1))::(25,u a.spent)::(26,u a.count)::fixed t) r = some v at e
  rcases Offer.look_cons e with ⟨rfl,rfl⟩ | e
  · rw [toNat_ofNat_lt (by omega)]
    exact step
  rcases Offer.look_cons e with ⟨rfl,rfl⟩ | e
  · rw [toNat_ofNat_lt (by omega)]
    exact used
  rcases Offer.look_cons e with ⟨rfl,rfl⟩ | e
  · rw [toNat_ofNat_lt (by omega)]
    exact made
  have lt := fixed_lt e
  rw [keep r lt]
  apply h
  rw [regs,Entry.look_skip (by omega),Entry.look_skip (by omega),Entry.look_skip (by omega)]
  exact e

theorem Judged.start (h : a.Judged t s) (ready : Overflow.Ready p) (v : a.Valid)
    (ht : Entry.warp t = a.row) :
    Write.Start Write.white (Ballot.accept.cast a.votes s) (Ballot.mask a.votes)
      (2^lane t-1) (!(a.votes (lane t))).toNat a.made a.index (a.row*128) p.draw.addr
      a.spent := by
  obtain ⟨safe,line,mask,keep⟩ := Ballot.accept_cast h.ready
  have hl := Entry.lane_lt t
  have hp : 2^lane t ≤ 2^31 := Nat.pow_le_pow_right (by decide) (by omega)
  have act := v.active
  have short := v.short
  have iter := v.iter
  have top := Overflow.top ready
  have rows := Overflow.rows_le p
  have wide := ready.bounded.width
  unfold Params.warps at act rows
  refine ⟨safe,line,mask,?_,(keep _ (by decide)).trans h.reject,?_,?_,?_,?_,
    (keep _ (by decide)).trans h.used,Ballot.mask_lt _,?_,by omega,by omega,by omega,by omega⟩
  · exact (keep _ (by decide)).trans ((h.hold 19 (u (2^lane t-1)) rfl).trans
      (congrArg some (toNat_ofNat_lt (by omega))))
  · exact (keep _ (by decide)).trans ((h.hold 26 (u a.made) rfl).trans
      (congrArg some (toNat_ofNat_lt (by omega))))
  · exact (keep _ (by decide)).trans ((h.hold 24 (u a.index) rfl).trans
      (congrArg some (toNat_ofNat_lt (by omega))))
  · have e := h.hold 13 (u (Entry.warp t*128)) rfl
    rw [ht] at e
    exact (keep _ (by decide)).trans (e.trans (congrArg some (toNat_ofNat_lt (by omega))))
  · exact (keep _ (by decide)).trans ((h.hold 5 (u p.draw.addr) rfl).trans
      (congrArg some (toNat_ofNat_lt ready.bounded.draw)))
  · cases a.votes (lane t) <;> decide

theorem Judged.save (h : a.Judged t s) (ready : Overflow.Ready p) (v : a.Valid)
    (ht : Entry.warp t = a.row) (fit : a.spent ≤ 24) (matchRow : a.Matches out)
    (row : Row p a.row N out) :
    ∃ z, Lane (machine p) t R M N (Ballot.accept.cast a.votes s) z (a.storeAt t) ∧
      a.Continue t z := by
  have hl := Entry.lane_lt t
  have g := a.guard_eq hl
  obtain ⟨z,path,safe,keep,made,step,result⟩ := Write.white_run (R := R) (M := M)
    (v := Offer.signed p.shift (a.second (lane t)).val (a.word (lane t)).val)
    (W := p.draw.field 8 (a.row*128+a.indexOf (lane t)))
    (Entry.listed ready.bounded.plain t) (h.start ready v ht)
    (fun hg => h.put ready v matchRow row (g.mp hg).1 (g.mp hg).2)
  have ew : (if Write.Stores (!(a.votes (lane t))).toNat a.made (Ballot.mask a.votes)
      (2^lane t-1) then p.draw.field 8 (a.row*128+a.indexOf (lane t)) else blank) =
      a.storeAt t := by
    funext l
    rw [storeAt]
    split
    · rename_i e
      exact propext ⟨fun u => ⟨(g.mp e).1,(g.mp e).2,u⟩,fun u => u.2.2⟩
    · rename_i e
      exact propext ⟨fun h => False.elim h,fun h => e (g.mpr ⟨h.1,h.2.1⟩)⟩
  rw [ew] at path
  rw [a.votes_total] at made result
  have low : ∀ i < 24, z.regs i = s.regs i := by
    intro i hi
    exact (keep i (.inl (hi.trans (by decide))) (hi.trans (by decide)).ne hi.ne
      (hi.trans (by decide)).ne).trans
        ((Ballot.accept_cast h.ready).2.2.2 i (hi.trans (by decide)).ne)
  refine ⟨z,path,?_⟩
  unfold Continue
  rcases result with ⟨full,pc,_⟩ | ⟨short,iter,pc,used⟩ | ⟨short,stop,pc,used⟩
  · rw [ite_eq_left (by omega)]
    exact ⟨safe,pc⟩
  · rw [ite_eq_right (by omega),ite_eq_left iter]
    exact ⟨safe,pc,h.hold.advance low fit short v.iter made step used⟩
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact (h.hold.advance low fit short v.iter made step used).arrive safe pc

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Round
