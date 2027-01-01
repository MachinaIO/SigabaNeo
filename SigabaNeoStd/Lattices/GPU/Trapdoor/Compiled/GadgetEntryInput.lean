import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetEntryLoad

/-!
# The first loads of `gadget_kernel` on a typed input

The proposal layout fixes the row of the cached product and the status
word for each width. A failed proposal skips the cached product.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Entry
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {p : Params} {tgt ap : ℕ → ℕ} {st : ℕ} {R : WriteSet} {N : Mem}

/-- Bytes of the proposal up to the end of its status word. -/
def proposalBytes (w : ℕ) : ℕ := 4*WorkLayout.drawStatus w+4

/-- A launch whose target holds the words `tgt` and whose proposal holds the
status `st` and the `ap` row `ap`. -/
structure Input (p : Params) (tgt : ℕ → ℕ) (st : ℕ) (ap : ℕ → ℕ) : Prop where
  admit : (launch p).Admits (kernel p.base p.width)
  bounded : Bounded p
  target : p.target.Fits p.heap (4*degree)
  draw : p.draw.Fits p.heap (proposalBytes p.width)
  targets : ∀ i < degree, p.target.initialized (machine p).init 4 i (tgt i)
  status : p.draw.initialized (machine p).init 4 (WorkLayout.drawStatus p.width) st
  row : ∀ i < degree, p.draw.initialized (machine p).init 4 (WorkLayout.ap p.width+i) (ap i)

theorem globals {p : Params} : ((kernel p.base p.width).vars 0).vars.filter (·.space == .global) = [] := rfl

/-- The physical load of the target word of the coefficient. -/
theorem readTargetWord (h : Input p tgt st ap) {t : Id p} (a : Active t)
    (hr : ∀ l, p.target.field 4 (coeff t) l → R l) :
    Load ((machine p).env t) R (machine p).init (.sp .global) 4
      (addPtr p.target.addr (4*coeff t)).toNat (tgt (coeff t)) :=
  Buffer.load h.target h.admit (globals (p := p)) (.inl rfl)
    (by unfold Active degree at *; omega) t hr (h.targets _ a)

/-- The physical load of the status word of the proposal. -/
theorem readStatus (h : Input p tgt st ap) (t : Id p)
    (hr : ∀ l, p.draw.field 4 (WorkLayout.drawStatus p.width) l → R l) :
    Load ((machine p).env t) R (machine p).init (.sp .global) 4
      (addPtr p.draw.addr (4*(WorkLayout.drawStatus p.width))).toNat st :=
  Buffer.load h.draw h.admit (globals (p := p)) (.inl rfl) (Nat.le_refl _) t hr h.status

/-- The physical load of the word of the `ap` row of the coefficient. -/
theorem readRow (h : Input p tgt st ap) {t : Id p} (a : Active t)
    (hr : ∀ l, p.draw.field 4 (WorkLayout.ap p.width+coeff t) l → R l) :
    Load ((machine p).env t) R (machine p).init (.sp .global) 4
      (addPtr p.draw.addr (4*(WorkLayout.ap p.width+coeff t))).toNat (ap (coeff t)) :=
  Buffer.load h.draw h.admit (globals (p := p)) (.inl rfl)
    (by unfold Active degree at a; unfold proposalBytes WorkLayout.drawStatus WorkLayout.ap WorkLayout.imageIndex; omega) t hr
    (h.row _ a)

theorem target_lt (h : Input p tgt st ap) {t : Id p} (a : Active t) : tgt (coeff t) < 2^32 :=
  (h.targets _ a).1

theorem status_lt (h : Input p tgt st ap) : st < 2^32 := h.status.1

theorem row_lt (h : Input p tgt st ap) {t : Id p} (a : Active t) : ap (coeff t) < 2^32 :=
  (h.row _ a).1

/-- Instructions 0 to 25 on a target word from the modulus on: the lane
reads only its target word and leaves for the status block. -/
theorem invalid (h : Input p tgt st ap) (ro : ∀ n i, R (.byte n none i)) {t : Id p}
    (a : Active t) (hq : ¬tgt (coeff t) < modulus)
    (ht : ∀ l, p.target.field 4 (coeff t) l → R l) :
    ∃ z, Lane (machine p) t R (machine p).init N ((machine p).env t).start z blank ∧
      Abs z 30 (probed t (tgt (coeff t))) := by
  obtain ⟨b,first,hb⟩ := enter (R := R) (N := N) h.bounded ro a
  obtain ⟨c,second,hc⟩ := probe (R := R) (N := N) h.bounded (target_lt h a) hb (readTargetWord h a ht)
  obtain ⟨z,last,hz⟩ := reject (R := R) (N := N) hq hc
  exact ⟨z,first.before (second.before last),hz⟩

/-- Instructions 0 to 27 on a target word below the modulus. -/
theorem inspect (h : Input p tgt st ap) (ro : ∀ n i, R (.byte n none i)) {t : Id p}
    (a : Active t) (hq : tgt (coeff t) < modulus)
    (ht : ∀ l, p.target.field 4 (coeff t) l → R l)
    (hs : ∀ l, p.draw.field 4 (WorkLayout.drawStatus p.width) l → R l) :
    ∃ z, Lane (machine p) t R (machine p).init N ((machine p).env t).start z blank ∧
      Abs z 28 (checked t (tgt (coeff t)) st) := by
  obtain ⟨b,first,hb⟩ := enter (R := R) (N := N) h.bounded ro a
  obtain ⟨c,second,hc⟩ := probe (R := R) (N := N) h.bounded (target_lt h a) hb (readTargetWord h a ht)
  obtain ⟨z,last,hz⟩ := status (R := R) (N := N) hq (status_lt h) hc (readStatus h t hs)
  exact ⟨z,first.before (second.before last),hz⟩

/-- Instructions 0 to 28 on a proposal whose status is not zero: the lane
reads its target word and the status word and leaves for the status block. -/
theorem failed (h : Input p tgt st ap) (ro : ∀ n i, R (.byte n none i)) {t : Id p}
    (a : Active t) (hq : tgt (coeff t) < modulus) (hn : st ≠ 0)
    (ht : ∀ l, p.target.field 4 (coeff t) l → R l)
    (hs : ∀ l, p.draw.field 4 (WorkLayout.drawStatus p.width) l → R l) :
    ∃ z, Lane (machine p) t R (machine p).init N ((machine p).env t).start z blank ∧
      Abs z 30 (checked t (tgt (coeff t)) st) := by
  obtain ⟨b,first,hb⟩ := inspect (R := R) (N := N) h ro a hq ht hs
  obtain ⟨z,last,hz⟩ := refuse (R := R) (N := N) hn hb
  exact ⟨z,first.before last,hz⟩

/-- Instructions 0 to 135 on a target word below the modulus and a proposal of
status zero: the lane reads its target word, the status word and its word of
the `ap` row. -/
theorem arrive (h : Input p tgt st ap) (ro : ∀ n i, R (.byte n none i)) {t : Id p}
    (a : Active t) (hq : tgt (coeff t) < modulus) (hz : st = 0)
    (ht : ∀ l, p.target.field 4 (coeff t) l → R l)
    (hs : ∀ l, p.draw.field 4 (WorkLayout.drawStatus p.width) l → R l)
    (hr : ∀ l, p.draw.field 4 (WorkLayout.ap p.width+coeff t) l → R l) :
    ∃ z, Lane (machine p) t R (machine p).init N ((machine p).env t).start z blank ∧
      Abs z 136 (accepted t (tgt (coeff t)) (ap (coeff t))) := by
  subst hz
  obtain ⟨b,first,hb⟩ := inspect (R := R) (N := N) h ro a hq ht hs
  obtain ⟨z,last,hz⟩ := fetch (R := R) (N := N) h.bounded (row_lt h a) hb (readRow h a hr)
  exact ⟨z,first.before last,hz⟩

/-- The three ways in which an entered lane ends its first loads. -/
theorem first (h : Input p tgt st ap) (ro : ∀ n i, R (.byte n none i)) {t : Id p}
    (a : Active t) (ht : ∀ l, p.target.field 4 (coeff t) l → R l)
    (hs : ∀ l, p.draw.field 4 (WorkLayout.drawStatus p.width) l → R l)
    (hr : ∀ l, p.draw.field 4 (WorkLayout.ap p.width+coeff t) l → R l) :
    ∃ z, Lane (machine p) t R (machine p).init N ((machine p).env t).start z blank ∧
      ((¬tgt (coeff t) < modulus ∧ Abs z 30 (probed t (tgt (coeff t)))) ∨
        (tgt (coeff t) < modulus ∧ st ≠ 0 ∧ Abs z 30 (checked t (tgt (coeff t)) st)) ∨
        (tgt (coeff t) < modulus ∧ st = 0 ∧
          Abs z 136 (accepted t (tgt (coeff t)) (ap (coeff t))))) := by
  by_cases hq : tgt (coeff t) < modulus
  · by_cases hn : st = 0
    · obtain ⟨z,run,hz⟩ := arrive (R := R) (N := N) h ro a hq hn ht hs hr
      exact ⟨z,run,.inr (.inr ⟨hq,hn,hz⟩)⟩
    · obtain ⟨z,run,hz⟩ := failed (R := R) (N := N) h ro a hq hn ht hs
      exact ⟨z,run,.inr (.inl ⟨hq,hn,hz⟩)⟩
  · obtain ⟨z,run,hz⟩ := invalid (R := R) (N := N) h ro a hq ht
    exact ⟨z,run,.inl ⟨hq,hz⟩⟩

/-- Two lanes share a byte of their target words only when they serve the
same coefficient. -/
theorem word_unique {s t : Id p} {l : Loc} (hs : p.target.field 4 (coeff s) l)
    (ht : p.target.field 4 (coeff t) l) : coeff s = coeff t :=
  Buffer.unique hs ht

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Entry
