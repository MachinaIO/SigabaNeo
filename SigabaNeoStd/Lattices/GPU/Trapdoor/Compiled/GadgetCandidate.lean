import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStage

/-!
# Reading the bucket, the signed candidate and its comparison prefix

The sentinel skips the remaining instructions. A large bucket uses the
additional word already read by the second guarded load.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Candidate
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open White.Candidate (bucketOf prefixOf bitsOf scan far scan_some far_none far_some pre_eq)
open White.Offer (lead lead_val)
open LiftFix (lo Yields)
open Distance (Trace)
open Distance.Trace (block enter push)
open Trial (center value)

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {base w : ℕ} {γ : SymRegs} {p : Trial.Params} {r : Trial.Prefix}

def loaded (r : Trial.Prefix) : LiftFix.Words := [(269,r.1.val),(281,r.2.val),(279,0)]

def inputs (p : Trial.Params) (r : Trial.Prefix) : LiftFix.Words :=
  [(269,r.1.val),(281,r.2.val),(279,0),(238,pickWide p.k),(223,lo (Trial.center p)),
    (176,2^p.k),(252,2^p.k-1)]

def scanned (p : Trial.Params) (r : Trial.Prefix) : LiftFix.Words :=
  (292,far r.1.val)::(291,scan r.1.val)::(293,0)::(294,16)::inputs p r

def result (p : Trial.Params) (r : Trial.Prefix) : LiftFix.Words :=
  [(279,lo (value p r)),(294,bucketOf r.1.val),(293,(lead r.1.val).val)]

def written (i : ℕ) := i == 279 || decide (288 ≤ i ∧ i ≤ 306)

theorem fit (hp : Trial.Valid p) (r : Trial.Prefix) : Trace.fits (inputs p r) := by
  have top := Nat.pow_le_pow_right (by decide : 0 < 2) hp.shift
  refine ⟨r.1.isLt,r.2.isLt,by decide,?_,Hint.lo_lt _,by omega,by omega,trivial⟩
  unfold pickWide
  split <;> decide

theorem result_fit (p : Trial.Params) (r : Trial.Prefix) : Trace.fits (result p r) :=
  ⟨Hint.lo_lt _,(White.Candidate.bucketOf_le _).trans_lt (by decide),
    (lead _).isLt.trans (by decide),trivial⟩

private theorem inspect (p : Trial.Params) (r : Trial.Prefix) :
    Yields (block 336 7) (inputs p r) (scanned p r) :=
  ⟨_,rfl,by live⟩

private theorem skip (miss : bucket (White.Candidate.bitsOf r.1.val) = none) :
    LiftFix.Covers (scanned p r) (result p r) := by
  unfold result lo
  rw [← Trial.value_word, valueOf_none _ miss,lead_val r.1.isLt]
  unfold bucketOf prefixOf
  rw [miss]
  exact ⟨rfl,rfl,rfl,trivial⟩

private theorem hit {b : Fin 16} (hp : Trial.Valid p) (ok : bucket (White.Candidate.bitsOf r.1.val) = some b) :
    Yields (block 344 15) (scanned p r) (result p r) := by
  unfold result lo
  rw [← Trial.value_word,valueOf_some hp.shift r.1.isLt r.2.isLt ok,lead_val r.1.isLt]
  unfold bucketOf prefixOf
  rw [ok]
  exact ⟨_,rfl,rfl,congrArg some (scan_some ok),congrArg some (pre_eq r.1.isLt),trivial⟩

theorem run (hc : (P.env t).code = (kernel base w).body) (hp : Trial.Valid p)
    (live : ∀ a ∈ γ, a.1 < 269) (hs : Abs s 336 (push (loaded r) γ))
    (req : Trace.reads (push (loaded r) γ) (inputs p r)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 359 (push (result p r) γ) := by
  have a := enter (P := P) (t := t) (R := R) (M := M) (N := N) written hs (fit hp r) req
  have a := a.more hc 7 rfl (inspect p r)
  have keep : ∀ e ∈ γ, written e.1 = false ∧ LiftFix.word (loaded r) e.1 = none := by
    intro e he
    have := live e he
    simp [written,loaded,LiftFix.word,Nat.beq_eq,show 279 ≠ e.1 by omega,
      show 269 ≠ e.1 by omega,show 281 ≠ e.1 by omega]
    omega
  cases e : bucket (White.Candidate.bitsOf r.1.val) with
  | none =>
    have b := a.jump hc (p := 292) (dest := 359) rfl (congrArg some (far_none e))
    exact (b.keep (skip e)).replace (result_fit p r) keep hs
  | some i =>
    have b := a.fall hc (p := 292) (dest := 359) rfl (congrArg some (far_some e))
    exact (b.more hc 15 rfl (hit hp e)).replace (result_fit p r) keep hs

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Candidate
