import PE.ExpLUT.Practical.IR.Source

/-! Assign every reserved bit to a unique graph operation. Positive allocation does not imply a trial used all its bits. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

def Sampling.extra : Sampling → ℕ
  | .plain => 0
  | .indexed _ e | .radix _ _ _ e => e
  | .retry .. => 4

def bodyBits (p : Params) (s : Sampling) := p.W * s.block p

def headBits (p : Params) := Extension.slots p * Extension.width

theorem budget (p : Params) (s : Sampling) :
    s.bits p = Extension.tapeBits (Extension.slots p) (bodyBits p s) s.extra := by
  cases s with
  | plain =>
    rw [Sampling.bits,keyBits,Sampling.extra,Extension.tapeBits,bodyBits,Sampling.block,Nat.one_mul]
    rfl
  | indexed | retry | radix => rfl

/-- The first extension attempt comes before the anchor columns.
Additional extension candidates start after all column retries. -/
def keySite (p : Params) (s : Sampling) (i : ℕ) :=
  if headBits p ≤ i ∧ i < headBits p + bodyBits p s then Op.samplePre else Op.extension

def setupAt (p : Params) (i : ℕ) := setupStart p + i * setupStride p
def encAt (p : Params) (i : ℕ) := p.n * ub + i * (p.n * db)

def setupSite (p : Params) (i : ℕ) : Op :=
  if i < setupStart p then .trap
  else if i < setupAt p p.mBar then .left
  else if i < setupAt p (afterLift p) then .lift
  else if i < setupAt p (afterLift p+2) then .message
  else if i < setupAt p (afterInit p) then .initial
  else if i < setupAt p (afterHelpers p) then .helpers
  else if i < setupAt p (afterHelpers p+p.ell*m p) then .top
  else .compact

def encSite (p : Params) (i : ℕ) : Op :=
  if i < p.n * ub then .ternary
  else if i < encAt p p.mB then .errA
  else if i < encAt p (p.mB+1) then .errMsg
  else if i < encAt p (helpersStart p) then .errInit
  else if i < encAt p (helpersStart p+helpers p) then .errH
  else if i < encAt p (helpersStart p+helpers p+p.ell*m p) then .errTop
  else .errCompact

/-- A partial inverse of the layout. The domain consists of the exact
reserved bit positions, even if an earlier trial returned successfully. -/
def owner (p : Params) (s : Sampling) (st : ExpLUTIR.Stage) (i : ℕ) : Option Op :=
  match st with
  | .setup => if i < setupBits p then some (setupSite p i) else none
  | .keyGen => if i < s.bits p then some (keySite p s i) else none
  | .enc => if i < encBits p then some (encSite p i) else none
  | .dec => none

theorem reserved (c : Config p) (st : ExpLUTIR.Stage) (i : ℕ) :
    (owner p c.sampling st i).isSome ↔ i < c.bits st := by
  cases st <;> simp [owner,Config.bits,apply_ite Option.isSome]

theorem site_correct {s : Sampling} {st : ExpLUTIR.Stage} {i : ℕ} {o : Op}
    (hit : owner p s st i = some o) : o.owner = some st := by
  cases st <;> simp only [owner,setupSite,keySite,encSite] at hit <;>
    first | contradiction | (split_ifs at hit <;> cases hit <;> rfl)

/-- Unique assignment to a real node in the validated stage. -/
theorem distinct (c : Config p) (st : ExpLUTIR.Stage) (i : Fin (c.bits st))
    {src : ExpLUTIR.Listing} {g : Body st} (ok : validate st src = some g) :
    ∃! op, op ∈ g.ops ∧ owner p c.sampling st i.val = some op ∧ op.owner = some st := by
  obtain ⟨op,hit⟩ := Option.isSome_iff_exists.mp ((reserved c st i.val).mpr i.isLt)
  have h := site_correct hit
  have hm : op ∈ sites st := by
    clear ok hit i g
    cases st <;> cases op <;> first | contradiction | decide
  exact ⟨op,⟨(List.mem_filter.mp (((no_redraw ok).2 op).mpr hm)).1,hit,h⟩,
    fun _ h' => Option.some.inj (h'.2.1.symm.trans hit)⟩

/-- Reads are compared even on short tapes, where a missing position is
different from a bit with value zero. -/
def Same (w v : List Bool) (start size : ℕ) : Prop :=
  ∀ j < size, w[start+j]? = v[start+j]?

def Owned (p : Params) (s : Sampling) (o : Op) (w v : List Bool) : Prop :=
  ∀ st i, owner p s st i = some o → w[i]? = v[i]?

theorem Same.sub {w v : List Bool} {a b m n : ℕ} (h : Same w v a n)
    (lo : a ≤ b) (hi : b+m ≤ a+n) : Same w v b m := by
  intro j hj
  rw [show b+j = a + (b+j-a) by omega]
  exact h _ (by omega)

theorem Same.slot_eq {w v : List Bool} {a n : ℕ} (h : Same w v a n) :
    slot w a n = slot v a n := by
  apply List.ext_getElem?
  intro i
  simp only [slot,List.getElem?_take,List.getElem?_drop]
  split
  next hi => rw [h _ hi]
  next => rfl

end
end AdvancedEncryption.ExpLUT.Practical.IR
