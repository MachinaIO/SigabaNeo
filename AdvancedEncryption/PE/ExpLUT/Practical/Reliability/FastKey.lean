import PE.ExpLUT.Practical.FastTransformChecks
import PE.ExpLUT.Practical.Correctness.Verdict
import PE.ExpLUT.Practical.Reliability.CalendarStages

/-! Finite KeyGen using integer radix-two transforms for the actual centers. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

open SpectralSampler Correctness AnchorTail


namespace RadixTwo
open Extension (slots slice first boundedColumn)
open ColumnRetry (check region start)
open FastTransform (rawColumn)

variable (d : ℕ) (P : Profile p) (D : Tables p)

/-- For correctness, the choice of perturbation centers is immaterial.
This proof works before imposing any spectral restriction. -/
theorem raw_sound (I : Input p) (w : List Bool) {x : Column p}
    (hx : (rawColumn d I P D).read w = some x) : row I x = I.u := by
  unfold rawColumn FiniteSampler.Draw.attempt FiniteSampler.Draw.thenRead at hx
  dsimp only at hx
  obtain ⟨y,_,hz⟩ := Option.bind_eq_some_iff.mp hx
  unfold FiniteSampler.Draw.map at hz
  dsimp only [Function.comp_apply] at hz
  obtain ⟨z,_,he⟩ := Option.map_eq_some_iff.mp hz
  subst x
  exact preimage_eq I (G_finish _ _ _)

theorem raw_size (I : Input p) : (rawColumn d I P D).size = columnBits p := by
  change Fintype.card (Fin (p.mB*p.n))*db + Fintype.card (Coordinate p)*db +
      db * (GPV.schedule p).length = (2*p.mB+p.tau)*p.n*db
  rw [Fintype.card_fin, GPV.schedule_length P.ok]
  simp only [Coordinate, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Params.mB]
  ring

variable (r : ℕ) (F : FinitePE.BP p) (K : PK p) (T : Trap p)

def read (I : Input p) (w : List Bool) :=
  Extension.layer (fun x : BitString (columnBits p) =>
    check ((rawColumn d I P D).read (List.ofFn x))) r
    (BitString.ofList (r * columnBits p) w)

theorem read_sound (I : Input p) (w : List Bool) {x : Column p}
    (h : read d P D r I w = some x) :
    row I x = I.u ∧ boundedColumn x := by
  unfold read Extension.layer at h
  obtain ⟨i,hi⟩ := ColumnRetry.first_some h
  obtain ⟨hx,hb⟩ := ColumnRetry.check_some.mp hi
  exact ⟨raw_sound d P D I _ hx,hb⟩

def rows (v : Key p) :=
  FiniteSampler.Draw.rows (finCongr (Fintype.card_fin p.W).symm) (r * columnBits p)
    fun i => read d P D r (target K T F v i)

/-- Reading all retries with fixed per-row addresses produces exactly
the finite draw. A successful earlier draw cannot shift later requests. -/
theorem addressed (v : Key p) (a : Extension.Profile) (extra : ℕ) (w : List Bool) :
    (rows d P D r F K T v).read (Extension.indexed a (Extension.encode p) (slots p)
      (region p r) extra w).2 =
    gather (fun i : Fin p.W => first r fun t =>
      check ((rawColumn d (target K T F v i) P D).read
        (List.ofFn (slice w (start p r i t) (columnBits p))))) := by
  dsimp only [rows, FiniteSampler.Draw.rows, Extension.indexed]
  apply congrArg gather
  funext i
  simp only [read, BitString.ofList_ofFn, Extension.layer]
  apply congrArg (first r)
  funext t
  apply congrArg check
  apply congrArg (rawColumn _ _ _ _).read
  apply congrArg (@List.ofFn Bool (columnBits p))
  funext j
  have hb := ColumnRetry.start_end r i t
  have h : j.val + columnBits p * t.val + (r * columnBits p) * i.val < region p r := by
    rw [start, add_assoc, Nat.add_le_add_iff_left] at hb
    rw [show j.val + columnBits p * t.val + r * columnBits p * i.val =
      (i.val*r+t.val)*columnBits p + j.val by ring]
    exact (Nat.add_lt_add_left j.isLt _).trans_le hb
  change (List.ofFn (slice w (slots p*Extension.width) (region p r))).getD
    (j.val + columnBits p * t.val + (r * columnBits p) * i.val) false = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left h]
  simp only [Option.getD_some, slice, start]
  apply congrArg (fun idx => w.getD idx false)
  ring

def collect (u : Fin (slots p) → ZMod p.q) (w : List Bool) : Option (Key p) :=
  let v := Extension.inflate p u
  ((rows d P D r F K T v).read w).bind (checkedKey v)

def key (a : Extension.Profile) (extra : ℕ) :=
  Extension.readKey a (Extension.encode p) (slots p) (region p r) extra (collect d P D r F K T)

variable (H : Fits p)
include H in
theorem sound (a : Extension.Profile) (extra : ℕ) (w u : List Bool)
    (hs : FinitePE.setup p factors w = some (K,T)) {k : Key p}
    (hk : key d P D r F K T a extra u = some k) : GeneratedKey.Sound K F k := by
  unfold key Extension.readKey at hk
  dsimp only at hk
  obtain ⟨x,_,hk⟩ := Option.bind_eq_some_iff.mp hk
  let v := Extension.inflate p x
  unfold collect at hk
  dsimp only at hk
  obtain ⟨c,hc,hk⟩ := Option.bind_eq_some_iff.mp hk
  have he (i) : row (target K T F v i) (c i) = (target K T F v i).u := by
    unfold rows FiniteSampler.Draw.rows at hc
    dsimp only at hc
    exact (read_sound d P D r _ _ (GeneratedKey.gather_at _ hc i)).1
  dsimp only [checkedKey] at hk
  split at hk
  · rename_i hb
    rw [← Option.some.inj hk]
    exact ⟨GeneratedKey.assembled_valid H.alg (GeneratedKey.setup_published H factors w hs) F v c he,hb⟩
  · cases hk

/-- One row trial models the original and five-candidate layouts.
For the column variant all r trials are reserved, including unused ones. -/
def body (a : Extension.Profile) (extra : ℕ) : KeyBody p factors where
  bits := Extension.tapeBits (slots p) (region p r) extra
  run F K T := key d P D r F K T a extra
  sound F K T w u _ hs hk := sound d P D r F K T H a extra w u hs hk

def core (a : Extension.Profile) (extra : ℕ) :=
  protocol H (body d P D r H a extra)

theorem verified (a : Extension.Profile) (extra : ℕ) (margin : Safe p) :
    Verified H (core d P D r H a extra) :=
  verify H _ margin

#print axioms raw_sound
#print axioms addressed
#print axioms verified

end RadixTwo
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
