import PE.ExpLUT.Practical.CircuitUniformFields

/-! Joint finite coin map for Enc. The secret and all six error groups use
the original physical offsets, arbitrary factors and the original cutoff. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n q k r u v : ℕ} {α β : Type}
open FinitePE
open ExpLUTSaved.EncNet (Frame RawInput)
open ExpLUTSaved.Uniform.SetupNet (small large)
variable {p : Params} (h : FinitePE.Fits p)

open BlockSampler

open ExpLUTSaved.EncNet (raw)
def config (p : Params) (f : Factors) : Noise.Config := ⟨p.sigmaChi,f,some p.errorCutoff⟩
def groupCount (p : Params) := p.mB+1+m p+helpers p+p.ell*m p+companions p
def errCost (p : Params) (f : Factors) (k : ℕ) := rows p.n (coeffCost (config p f) k)
def ternaryCost (p : Params) :=
  rows p.n (residueCost (large p) + (mulCost (large p)+addCost (large p)) + 1)
def rawCost (p : Params) (f : Factors) :=
  let a := errCost p f (small p)
  let b := errCost p f (large p)
  ternaryCost p + (rows p.mB b + (a + (rows (m p) a + (rows (helpers p) a +
    (rows (p.ell*m p) a + (rows (companions p) b + 0 + 1) + 1) + 1) + 1) + 1) + 1) + 1

variable {D : Ctx S} {coin : S → List Bool}

def err [NeZero q] (hq : q ≤ 2^k) (e : Bus D (encBits p) coin) (f : Factors) (i : ℕ)
    (hi : i < groupCount p) :
    Build D (errCost p f k) (Vec p.n Z) (fun t =>
      FinitePE.noisePoly f p.n q p.sigmaChi (some p.errorCutoff) (coin t) (p.n*ub+i*p.n*db)) := by
  apply RingNet.noisePoly (config p f) hq e
  intro hz
  change p.sigmaChi ≠ 0 at hz
  rw [encBits,ite_eq_right hz,Nat.add_assoc]
  apply Nat.add_le_add_left
  have r := Nat.mul_le_mul_right db (Nat.mul_le_mul_right p.n hi)
  rw [Nat.succ_mul,Nat.add_mul] at r
  exact r

def groupErr [NeZero q] (hq : q ≤ 2^k) (e : Bus D (encBits p) coin) (f : Factors)
    (off : ℕ) (hi : off+n ≤ groupCount p) :
    Build D (rows n (errCost p f k)) (Vec n (Vec p.n Z)) (fun t =>
      gather fun i => FinitePE.noisePoly f p.n q p.sigmaChi (some p.errorCutoff)
        (coin t) (p.n*ub+(off+i.val)*p.n*db)) := by
  apply collect (sv _ sz)
  intro i _ r
  exact err hq (e.trans r) f _ (by omega)

include h
def ternary (e : Bus D (encBits p) coin) :
    Build D (ternaryCost p) (Wide p) (fun t => gather fun i => do
      let u ← bounded (coin t) (i.val*ub) 3
      return (u : ZMod p.Q) - 1) := by
  let : NeZero p.Q := ⟨h.hQ.ne'⟩
  apply collect sz
  intro i K r
  have hi : i.val*ub+Residue.ub ≤ encBits p := by
    have := Nat.mul_le_mul_right ub i.isLt
    rw [Nat.succ_mul] at this
    exact this.trans (Nat.le_add_right _ _)
  have eq (t : S) :
      ((bounded (coin t) (i.val*ub) 3).bind (fun j => some ((j : ZMod p.Q)-1))) =
      ((bounded (coin t) (i.val*ub) 3).map (Nat.cast : ℕ → ZMod p.Q)).bind
        (fun z => some (z-1)) := by
    cases bounded (coin t) (i.val*ub) 3 <;> rfl
  change Build K _ _ (fun t =>
    (bounded (coin t) (i.val*ub) 3).bind (fun j => some ((j : ZMod p.Q)-1)))
  simp only [eq]
  apply Build.bind (sampled h.QBits (e.trans r) _ _ hi) sz
  intro _ _ _ w
  exact Build.purePlan (minus h.QBits w (zc 1))

def draw (f : Factors) (d0 : Bus D (encBits p) coin) :
    Build D (rawCost p f) (Both (Wide p) (CipherW p))
      (fun t => raw p f (coin t)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  let : NeZero p.Q := ⟨h.hQ.ne'⟩
  have st := sb (sv p.n (sz (q := p.Q) (S := S))) (cipherParser h).stable
  have sc {j q : ℕ} : Stable (S := S) (Vec j (Vec p.n (@Z _ q))) :=
    sv _ (sv _ sz)
  unfold raw
  apply Build.bind (ternary h d0) st
  intro G g s ws
  have d1 := d0.trans g
  have A := groupErr h.QBits d1 f 0 (n := p.mB) (by unfold groupCount; omega)
  simp only [zero_add] at A
  apply Build.bind A st
  intro I i a wa
  have gi := d1.trans i
  apply Build.bind (err h.qBits gi f p.mB (by unfold groupCount; omega)) st
  intro J j msg wm
  let l := p.mB+1+m p
  apply Build.bind (groupErr h.qBits (gi.trans j) f (p.mB+1) (n := m p)
    (by unfold groupCount; omega)) st
  intro K k init wi
  have gk := (gi.trans j).trans k
  apply Build.bind (groupErr h.qBits gk f l (n := helpers p)
    (by unfold groupCount l; omega)) st
  intro L r help wh
  apply Build.bind (groupErr h.qBits (gk.trans r) f (l+helpers p) (n := p.ell*m p)
    (by unfold groupCount l; omega)) st
  intro M d top wt
  apply Build.bind (v := 0) (f := fun t c => some (s t,a t,msg t,init t,help t,top t,c))
    (groupErr h.QBits ((gk.trans r).trans d) f (l+helpers p+p.ell*m p)
      (n := companions p) le_rfl) st
  intro N u c wc
  have du := d.trans u
  have ru := r.trans du
  have ku := k.trans ru
  have ju := j.trans ku
  exact Build.ret ⟨sv _ sz (i.trans ju) ws,sc ju wa,sv _ sz ku wm,sc ru wi,
    sc du wh,sc u wt,wc⟩

def drawFrame {D : Ctx (Frame (encBits p) n)} (f : Factors) (e : initial _ _ ≼ₛ D) :
    Build D (rawCost p f) (Both (Wide p) (CipherW p)) (fun t => raw p f t.1.val) := by
  exact draw h f (coins.trans e)

end
end ExpLUTSaved.Uniform.EncNet
