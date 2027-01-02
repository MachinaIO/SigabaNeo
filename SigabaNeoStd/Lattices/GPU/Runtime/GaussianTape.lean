import SigabaNeoStd.Lattices.GPU.Runtime.Coins
import SigabaNeoStd.Probability.Families
import SigabaNeoStd.Circuit.RingOps.Direct.Gaussian.Attempt

/-! Finite-tape Gaussian proposals. Compare every triple of every test
for the current attempt in parallel. Acceptance uses exactly the run
parity and test order of the fixed circuit. Unused suffixes always belong
to the same coefficient, including on early acceptance or exhaustion. -/

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX SigabaNeo.Fixed PtxSym
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

open SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Direct.Kernels
open SigabaNeo.Lattices.Trapdoor.MP12.Dyadic
open SigabaNeo.Tape (bitsVal bitsVal_lt)

namespace GaussianTape

def magnitude (x : ℕ) (cs : List Bool) := cs.tail.take (magnitudeBits x)
def threshold (x : ℕ) (cs : List Bool) := bitsVal ((magnitude x cs).take (2*x))
def tape (x : ℕ) (cs : List Bool) := cs.drop (1 + magnitudeBits x)
def slice (x : ℕ) (cs : List Bool) (t : ℕ) :=
  ((tape x cs).drop (t*testBits x)).take (testBits x)

def question (x : ℕ) (cs : List Bool) (t j k : ℕ) : ℕ × ℕ :=
  let w := 2*x
  let a := slice x cs t
  let p := j*(w+w+w)
  match k with
  | 0 => (fieldV a p w, threshold x cs)
  | 1 => (fieldV a (p+w) w, threshold x cs)
  | _ => (fieldV a (p+w+w) w, prevS w a j)

theorem short (bs : List Bool) (w : ℕ) : bitsVal (bs.take w) < 2^w :=
  (bitsVal_lt _).trans_le (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))

theorem fits (x : ℕ) (cs : List Bool) (t j k : ℕ) :
    (question x cs t j k).1 < 2^(2*x+1) ∧ (question x cs t j k).2 < 2^(2*x+1) := by
  have big : 2^(2*x) < 2^(2*x+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hf (l : List Bool) (p : ℕ) : fieldV l p (2*x) < 2^(2*x+1) :=
    (short _ _).trans big
  have hr (l : List Bool) : prevS (2*x) l j < 2^(2*x+1) := by
    rw [prevS]; split
    · exact big
    · exact hf _ _
  have ht : threshold x cs < 2^(2*x+1) := (short _ _).trans big
  match k with
  | 0 => exact ⟨hf _ _,ht⟩
  | 1 => exact ⟨hf _ _,ht⟩
  | _+2 => exact ⟨hf _ _,hr _⟩

def pair (x : ℕ) (cs : ℕ → List Bool) (k : ℕ) :=
  question x (cs (k/3/(4*x)/x)) (k/3/(4*x)%x) (k/3%(4*x)) (k%3)

def slot (x r t j k : ℕ) := ((r*x+t)*(4*x)+j)*3+k

variable {n x r t j k : ℕ} {l : List Artifact} (h : HasImages l)

def compare (n x : ℕ) (cs : ℕ → List Bool) : Checked l (ℕ → Bool) :=
  Order.lt h (n*x*(4*x)*3) (2*x+1) (fun k => (pair x cs k).1) (fun k => (pair x cs k).2)

theorem value_compare (cs : ℕ → List Bool) (hr : r < n) (ht : t < x)
    (hj : j < 4*x) (hk : k < 3) :
    (compare h n x cs).value (slot x r t j k) =
      decide ((question x (cs r) t j k).1 < (question x (cs r) t j k).2) := by
  have lt : slot x r t j k < n*x*(4*x)*3 :=
    Digits.within (Digits.within (Digits.within hr ht) hj) hk
  have f := fits x (cs (slot x r t j k/3/(4*x)/x))
    (slot x r t j k/3/(4*x)%x) (slot x r t j k/3%(4*x)) (slot x r t j k%3)
  rw [compare,Order.value_lt _ _ _ _ lt f.1 f.2]
  simp only [pair,slot,Digits.row _ hk,Digits.column _ hk,Digits.row _ hj,Digits.column _ hj,
    Digits.row _ ht,Digits.column _ ht]

def success (x : ℕ) (results : ℕ → Bool) (r t j : ℕ) :=
  results (slot x r t j 0) && (results (slot x r t j 1) && results (slot x r t j 2))

theorem value_success (cs : ℕ → List Bool) (hr : r < n) (ht : t < x) (hj : j < 4*x) :
    success x (compare h n x cs).value r t j =
      flagS (2*x) (threshold x (cs r)) (slice x (cs r) t) j := by
  rw [success,value_compare h cs hr ht hj (by decide : 0 < 3),
    value_compare h cs hr ht hj (by decide : 1 < 3),
    value_compare h cs hr ht hj (by decide : 2 < 3),flagS,Bool.decide_and,Bool.decide_and]
  rfl

def accepted (x : ℕ) (results : ℕ → Bool) (r : ℕ) :=
  (List.range x).all fun t => runB (success x results r t) (4*x) 0

theorem value_accepted (x : ℕ) (cs : ℕ → List Bool) (hr : r < n) :
    accepted x (compare h n x cs).value r =
      tests x (threshold x (cs r)) x (tape x (cs r)) := by
  apply Bool.eq_iff_iff.mpr
  have e := tests_iff x (threshold x (cs r)) (tape x (cs r)) x 0
  simp only [Nat.zero_mul,List.drop_zero,Nat.zero_add] at e
  simp only [accepted,List.all_eq_true,List.mem_range,e]
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  have g := evenRun_eq (2*x) (threshold x (cs r)) (slice x (cs r) t) (4*x) 0
  simp only [Nat.zero_mul,List.drop_zero,prevS] at g
  have f := runB_congr (s := success x (compare h n x cs).value r t)
    (r := flagS (2*x) (threshold x (cs r)) (slice x (cs r) t)) (4*x) 0
    (fun j _ hj => value_success h cs hr ht (by omega))
  rw [f,← g]
  rfl

def attempt (n x : ℕ) (cs : ℕ → List Bool) : Checked l (ℕ → Option ℤ) :=
  (compare h n x cs).map fun results r =>
    let m : ℤ := bitsVal (magnitude x (cs r))
    if accepted x results r then some (if (cs r).headD false then -1-m else m) else none

theorem value_attempt (x : ℕ) (cs : ℕ → List Bool) (hr : r < n) :
    (attempt h n x cs).value r = attemptVal x (cs r) := by
  simp only [attempt,Checked.value_map,value_accepted h x cs hr]
  rfl

/-- Read the requested proposal without constructing the unused proposals
of that coefficient. The offset uses the full fixed tape stride. -/
def proposals (x : ℕ) (cs : List Bool) : Arrays.View (ℕ → List Bool) :=
  let read := (Coins.blocks (attemptBits x) cs).get
  ⟨fun j r => read (r*(8*x*x)+j)⟩

private theorem proposal_eq (x : ℕ) (cs : List Bool) (j r : ℕ) (hj : j < 8*x*x) :
    (proposals x cs).get j r =
      ((CoinBlocks.block (tapeBits x) cs r).drop (j*attemptBits x)).take (attemptBits x) := by
  simp only [proposals,Coins.blocks_eq]
  rw [← CoinBlocks.block_block (attemptBits x) (8*x*x) cs r j hj]
  symm
  apply CoinBlocks.slice_eq_block
  rw [CoinBlocks.block,List.length_ofFn,tapeBits,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hj

/-- Store only the earliest result of each lane. The new array no longer
holds a reference to the previous comparison buffers. -/
private def keep (n : ℕ) (found a : ℕ → Option ℤ) : Arrays.View (Option ℤ) :=
  let table := Array.ofFn fun i : Fin n => (found i).or (a i)
  ⟨fun i => table[i]?.getD none⟩

private theorem keep_eq (found a : ℕ → Option ℤ) (hr : r < n) :
    (keep n found a).get r = (found r).or (a r) := by
  simp [keep,Array.getElem?_ofFn,hr]

/-- A batch stops as soon as each output has an accepted proposal.
Otherwise advance by an entire attempt, preserving the earliest success. -/
def rounds (n x : ℕ) (supply : ℕ → ℕ → List Bool) :
    ℕ → ℕ → (ℕ → Option ℤ) → Checked l (ℕ → ℤ)
  | 0, _, found => .pure (fun r => (found r).getD 0)
  | k+1, j, found =>
    (attempt h n x (Arrays.memo n (supply j)).get).bind fun a =>
      let saved := (keep n found a).get
      if (List.range n).all (fun r => (saved r).isSome) then .pure (fun r => (saved r).getD 0)
      else rounds n x supply k (j+1) saved

theorem value_rounds (x k j : ℕ) (cs : List Bool) (found : ℕ → Option ℤ) (hr : r < n)
    (limit : j+k ≤ 8*x*x) :
    (rounds h n x (proposals x cs).get k j found).value r = (found r).getD
      (readAttempts x k ((CoinBlocks.block (tapeBits x) cs r).drop (j*attemptBits x))) := by
  induction k generalizing j found with
  | zero => rw [rounds,Checked.value_pure,readAttempts]
  | succ k ih =>
    have hj : j < 8*x*x := by omega
    simp only [rounds,Arrays.memo_eq,Checked.value_bind,readAttempts]
    have a := (value_attempt h x ((proposals x cs).get j) hr).trans
      (congrArg (attemptVal x) (proposal_eq x cs j r hj))
    split
    · rename_i done
      have someVal := List.all_eq_true.mp done r (List.mem_range.mpr hr)
      rw [Checked.value_pure,keep_eq _ _ hr,a]
      rw [keep_eq _ _ hr,a] at someVal
      cases e : found r with
      | some z => rfl
      | none =>
        cases prop : attemptVal x (((CoinBlocks.block (tapeBits x) cs r).drop
            (j*attemptBits x)).take (attemptBits x)) with
        | some z => rfl
        | none => simp [e,prop] at someVal
    · rw [ih _ _ (by omega),keep_eq _ _ hr,a,List.drop_drop,← Nat.succ_mul]
      cases found r <;> cases attemptVal x (((CoinBlocks.block (tapeBits x) cs r).drop
        (j*attemptBits x)).take (attemptBits x)) <;> rfl

def sample (n N K x : ℕ) (cs : List Bool) : Checked l (List ℕ) :=
  (rounds h (n*N) x (proposals x cs).get (8*x*x) 0 (fun _ => none)).map fun z =>
    (List.range (n*N)).map fun r => (z r : ZMod (modQ K)).val % 2^K

theorem value_sample (n N K x : ℕ) (cs : List Bool) :
    (sample h n N K x cs).value = sampleCoefs N K n (tapeBits x) (gaussCoef K x) cs := by
  rw [sample,Checked.value_map,sampleCoefs]
  apply List.map_congr_left
  intro r hr
  rw [value_rounds _ _ _ _ _ _ (List.mem_range.mp hr) (by omega),Nat.zero_mul,List.drop_zero]
  rfl

end GaussianTape
end SigabaNeo.Lattices.GPU.Runtime
