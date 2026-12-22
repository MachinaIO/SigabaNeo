import PE.ExpLUT.Practical.Reliability.CalendarProjections

/-! Consume the actual packed helper and message producers and the contiguous output bands of both evaluation rounds. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Block
open PackedRing
set_option maxRecDepth 3300

abbrev Query := PackedEval.Query
abbrev date := PackedEval.date
abbrev ct := PackedEval.ciphertext

variable (K : PK calendar) (q : Query) (r : Rank)
theorem helper_mem : exponent r ∈ PackedEval.helperList := by
  rw [show PackedEval.helperList = exponents by decide +kernel]
  exact exponent_mem r

def pubH (b : Fin 2) :=
  allocated false (fun j : Lane => PackedEval.pubHelper K b (exponent r) j)

theorem pubH_eq (b : Fin 2) :
    Many (pubH K r b) (helperWords (K.2.2.2.1 b) r) := by
  intro j
  apply emitted (b := fun j : Lane => PackedEval.pubHelper K b (exponent r) j) (i := j)
  have h := PackedEval.public_helper K (helper_mem r) j.isLt b.val
  have he : (toPublic K).H (PackedEval.g (exponent r)) b.val j.val =
      helperWords (K.2.2.2.1 b) r j := by
    have ht : (if b.val = 0 then (0 : Fin 2) else 1) = b := by split <;> omega
    simp only [toPublic,PackedEval.g,ht]
    change atD _ (FinitePE.base calendar (calendar.generator^exponent r % (2*calendar.n)) j.val) = _
    rw [helper_column _ (exponent_mem r) j,rank_eq];rfl
  rw [he] at h
  exact h

def encryptedH :=
  allocated false (fun j : Lane => PackedEval.helper K q (exponent r) j)

def cipherHelper := op false true 0 (encryptedH K q r) (pubH K r 1)

theorem encryptedH_eq : Many (encryptedH K q r) (helperWords (ct K q).2.2.2.1 r) := by
  intro j
  apply emitted (b := fun j : Lane => PackedEval.helper K q (exponent r) j) (i := j)
  have h := (PackedEval.producer K q).helper _ (helper_mem r) j j.isLt
  have he : FinitePE.base calendar (PackedEval.g (exponent r)) j.val = r.val*60+j.val :=
    (helper_column _ (exponent_mem r) j).trans (by rw [rank_eq])
  rw [he] at h
  exact h

theorem online_helper : Many (cipherHelper K q r) (deltaH K (ct K q) r) :=
  delta (encryptedH_eq K q r) (pubH_eq K r 1)

def beginPhase := op false true 0
  (store false (fun _ => PackedEval.messageSlots K q)) (single false (K.2.1 1))

theorem begin_eq : One (beginPhase K q) ((ct K q).2.1 - K.2.1 1) :=
  minus_eq (Spectrum.store (p := 0) (x := fun _ => PackedEval.messageSlots K q)
    (PackedEval.producer K q).message) (single_one _)

variable {n : ℕ} (qs : Fin n → Query)

def evaluated := PackedEval.packedOutput K (PackedEval.pad qs)

def band (out : Memory) (b : ℕ) := shift false (b*60) out

theorem band_eq {out : Memory} {b : ℕ} {v : Lane → PolyQ}
    (h : ∀ j : Lane, Spectrum false (PackedRing.read false out (b*60+j)) (v j)) :
    Many (band out b) v := by
  intro j m hm i
  have he := h j m hm i
  have ha : b*60*span false + PackedRing.offset false j.val (PackedRing.index false m) i =
      PackedRing.offset false (b*60+j.val) (PackedRing.index false m) i := by
    unfold span PackedRing.offset;ring
  simp only [band,PackedRing.read,shift,ha]
  exact he

def outPub (b : ℕ) (j : Lane) := (evaluate K 0 date).1 b j
def outCT (j : Lane) := (evaluate K (ct K q) date).2 j

theorem public_band (b : ℕ) (hb : b < 2) :
    Many (band (evaluated K qs) b) (outPub K b) := by
  apply band_eq
  rw [evaluated,PackedEval.packed_eq]
  exact fun j => (PackedEval.evaluation K qs).publicRows b hb j j.isLt

theorem query_band (i : Fin n) :
    Many (band (evaluated K qs) (2+i.val)) (outCT K (qs i)) := by
  apply band_eq
  rw [evaluated,PackedEval.packed_eq]
  exact fun j => (PackedEval.evaluation K qs).queryRows i j j.isLt

#print axioms begin_eq
#print axioms online_helper
#print axioms public_band
#print axioms query_band
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
