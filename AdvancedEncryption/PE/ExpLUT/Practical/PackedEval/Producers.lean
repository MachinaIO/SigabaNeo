import PE.ExpLUT.Practical.PackedEval.API

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}
/-- Immutable outputs of the prevalidated coefficient producers. -/
structure Query where
  x : Attr calendar
  bit : Bool
  s : Big
  err : Cipher

def ciphertext (K : Pub) (q : Query) := encrypt K q.x q.bit q.s q.err
def selector (e j : ℕ) := rank e*60+j
def compIndex (p j k : ℕ) := (p*60+j)*60+k

def side (r : ℕ) : Fin 2 := if r=0 then 0 else 1

def pubHelper (K : Pub) (r e j : ℕ) :=
  if e=0 then put false (Compact.atD (K.2.2.1 (side r)) j)
  else put false (Compact.atD (K.2.2.2.1 (side r)) (selector e j))

def pubTop (K : Pub) (p j : ℕ) :=
  if shift p = 0 then put false (Compact.atD K.2.2.2.2.1 (p*60+j))
  else autoLeft (shift p) (pubHelper K 0 (256-shift p) j)

def pubComp (K : Pub) (r p k j : ℕ) :=
  put true (Compact.atD (K.2.2.2.2.2 (side r)) (compIndex p j k))

def secretSlots (q : Query) := put true q.s

def helper (K : Pub) (q : Query) (e j : ℕ) :=
  let z := if e=0 then Compact.atD q.err.2.2.1 j else Compact.atD q.err.2.2.2.1 (selector e j)
  let v := add (put false z) (pubHelper K 1 e j)
  sub (add v (times (secretSlots q) (pubHelper K 0 e j)))
    (payloadSlots (secretSlots q) e j)

def symbol (q : Query) (p : ℕ) :=
  if h : p < calendar.ell then (q.x ⟨p,h⟩).val else 0

def bottomSlots (K : Pub) (q : Query) (p j : ℕ) :=
  let e := shift p
  if e = 0 then
    let z := put false (Compact.atD q.err.2.2.2.2.1 (p*60+j))
    let a := sub z (times (secretSlots q) (pubTop K p j))
    add a (moveSlots (payloadSlots (secretSlots q) 0 j) (8*symbol q p))
  else autoLeft e (sub (pubHelper K 1 (256-e) j) (helper K q (256-e) j))

def compactSlots (K : Pub) (q : Query) (p k j : ℕ) (bot : Buffer) :=
  let s := autoLeft (shift p) (secretSlots q)
  let z := put true (Compact.atD q.err.2.2.2.2.2 (compIndex p j k))
  let v := add (add z (pubComp K 1 p k j)) (times s (pubComp K 0 p k j))
  encDelta (decide (k%2=0)) v s (ntt (digits bot (k/2)))

def anchorSlots (K : Pub) (q : Query) (j : Fin calendar.mB) :=
  let z := put true (q.err.1 j)
  add (add z (put true (K.1 1 j))) (times (secretSlots q) (put true (K.1 0 j)))

def messageSlots (K : Pub) (q : Query) :=
  let z := put false q.err.2.1
  let v := add (add z (times (secretSlots q) (put false (K.2.1 0)))) (put false (K.2.1 1))
  if q.bit then add v (ntt halfWords) else v

variable (K : Pub) (q : Query)
theorem selector_ok (he : e ∈ helperList) (hj : j < 60) :
    selector e j < helpers calendar ∧ FinitePE.base calendar (g e) j = selector e j ∧
    calendar.helperIndices[selector e j/60]?.getD 1 = g e ∧ selector e j%60 = j := by
  obtain ⟨hl,hr,hg⟩ := rank_ok he
  have h : selector e j/60=rank e := by unfold selector;omega
  rw [h,FinitePE.base,hr,helper_count]
  exact ⟨by unfold selector;omega,rfl,hg,by unfold selector;omega⟩

theorem public_init (r j : ℕ) :
    Spectrum false (pubHelper K r 0 j) ((toPublic K).init r j) :=
  put_spec false _

theorem public_helper (he : e ∈ helperList) (hj : j < 60) (r : ℕ) :
    Spectrum false (pubHelper K r e j) ((toPublic K).H (g e) r j) := by
  have hn := ((good_helper _).mp he).1.ne'
  rw [pubHelper,ite_eq_right hn,← (selector_ok he hj).2.1]
  exact put_spec false _

theorem public_top (hp : p < 32) (hj : j < 60) :
    Spectrum false (pubTop K p j) ((toPublic K).top p j) := by
  have he := shift_ok hp
  rw [pubTop]
  change Spectrum false _ (if p < 2 then Compact.atD K.2.2.2.2.1 (p*60+j) else
    autCoeffs N (Compact.mask calendar p)
      ((toPublic K).H (g (256-Compact.switchExponent calendar p)) 0 j))
  by_cases h : p<2
  · rw [ite_eq_left h,ite_eq_left (he.1.mpr h)];exact put_spec _ _
  · rw [ite_eq_right h,ite_eq_right (mt he.1.mp h),shift_eq hp (by omega),he.2.1]
    exact rotate (public_helper K (he.2.2 (by omega)).2 hj 0) _

theorem public_comp (r p k j : ℕ) :
    Spectrum true (pubComp K r p k j) ((toPublic K).compressed r (compIndex p j k)) :=
  put_spec true _

theorem sec : Spectrum false (secretSlots q) (Compact.secret calendar q.s) :=
  (put_spec true q.s).secret

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
