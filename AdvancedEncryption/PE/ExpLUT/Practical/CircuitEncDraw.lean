import PE.ExpLUT.Practical.CircuitFields

/-! Joint finite coin map for Enc. The secret and all six error groups use
the original physical offsets, arbitrary factors and the original cutoff. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.EncNet
open Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n q k r u v : ℕ} {α β : Type}
open FinitePE
open SetupNet (small large)
variable {p : Params} (h : FinitePE.Fits p)

open BlockSampler

def raw (p : Params) (f : Factors) (w : List Bool) : Option (Big p × CT p) := do
  let s : Big p ← gather fun i => do
    let u ← bounded w (i.val*ub) 3
    return (u : ZMod p.Q) - 1
  let atPoly := fun i => p.n*ub + i*p.n*db
  let err := fun i => FinitePE.noisePoly f p.n p.q p.sigmaChi (some p.errorCutoff) w (atPoly i)
  let bigErr := fun i => FinitePE.noisePoly f p.n p.Q p.sigmaChi (some p.errorCutoff) w (atPoly i)
  let A ← gather fun i : Fin p.mB => bigErr i.val
  let msg ← err p.mB
  let init ← gather fun i : Fin (m p) => err (p.mB+1+i.val)
  let a := p.mB+1+m p
  let h ← gather fun i : Fin (helpers p) => err (a+i.val)
  let top ← gather fun i : Fin (p.ell*m p) => err (a+helpers p+i.val)
  let c ← gather fun i : Fin (companions p) => bigErr (a+helpers p+p.ell*m p+i.val)
  return (s,A,msg,init,h,top,c)

theorem raw_eq (f : Factors) (w : List Bool) (K : PK p) (x : Attr p) (b : Bool) :
    FinitePE.enc f x b K w = (raw p f w).bind fun z => some (encrypt K x b z.1 z.2) := by
  simp only [FinitePE.enc,raw,bind,Option.bind_assoc,Option.bind_some,pure]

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

variable {D : Ctx (Tape (encBits p))}

theorem err [NeZero q] (hq : q ≤ 2^k) (e : src _ ⊆ D) (f : Factors) (i : ℕ)
    (hi : i < groupCount p) :
    Build D (errCost p f k) (Vec p.n Z) (fun t =>
      FinitePE.noisePoly f p.n q p.sigmaChi (some p.errorCutoff) t.val (p.n*ub+i*p.n*db)) := by
  apply RingNet.noisePoly (config p f) hq e
  intro hz
  change p.sigmaChi ≠ 0 at hz
  rw [encBits,ite_eq_right hz,Nat.add_assoc]
  apply Nat.add_le_add_left
  have r := Nat.mul_le_mul_right db (Nat.mul_le_mul_right p.n hi)
  rw [Nat.succ_mul,Nat.add_mul] at r
  exact r

theorem groupErr [NeZero q] (hq : q ≤ 2^k) (e : src _ ⊆ D) (f : Factors)
    (off : ℕ) (hi : off+n ≤ groupCount p) :
    Build D (rows n (errCost p f k)) (Vec n (Vec p.n Z)) (fun t =>
      gather fun i => FinitePE.noisePoly f p.n q p.sigmaChi (some p.errorCutoff)
        t.val (p.n*ub+(off+i.val)*p.n*db)) := by
  apply collect (sv _ sz)
  intro i _ r
  exact err hq (e.trans r) f _ (by omega)

include h
theorem ternary (e : src _ ⊆ D) :
    Build D (ternaryCost p) (Wide p) (fun t => gather fun i => do
      let u ← bounded t.val (i.val*ub) 3
      return (u : ZMod p.Q) - 1) := by
  let : NeZero p.Q := ⟨h.hQ.ne'⟩
  apply collect sz
  intro i K r
  have hi : i.val*ub+Residue.ub ≤ encBits p := by
    have := Nat.mul_le_mul_right ub i.isLt
    rw [Nat.succ_mul] at this
    exact this.trans (Nat.le_add_right _ _)
  have eq (t : Tape (encBits p)) :
      ((bounded t.val (i.val*ub) 3).bind (fun j => some ((j : ZMod p.Q)-1))) =
      ((bounded t.val (i.val*ub) 3).map (Nat.cast : ℕ → ZMod p.Q)).bind
        (fun z => some (z-1)) := by
    cases bounded t.val (i.val*ub) 3 <;> rfl
  change Build K _ _ (fun t =>
    (bounded t.val (i.val*ub) 3).bind (fun j => some ((j : ZMod p.Q)-1)))
  simp only [eq]
  apply Build.bind (sampled h.QBits (e.trans r) _ _ hi) sz
  intro _ _ _ w
  exact Build.purePlan (minus h.QBits w (zc 1))

theorem draw (f : Factors) :
    Build (src (encBits p)) (rawCost p f) (Both (Wide p) (CipherW p))
      (fun t => raw p f t.val) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  let : NeZero p.Q := ⟨h.hQ.ne'⟩
  have st := sb (sv p.n (sz (q := p.Q) (S := Tape (encBits p)))) (cipherParser h).stable
  have sc {j q : ℕ} : Stable (S := Tape (encBits p)) (Vec j (Vec p.n (@Z _ q))) :=
    sv _ (sv _ sz)
  unfold raw
  apply Build.bind (ternary h Set.Subset.rfl) st
  intro G g s ws
  have A := groupErr h.QBits g f 0 (n := p.mB) (by unfold groupCount; omega)
  simp only [zero_add] at A
  apply Build.bind A st
  intro I i a wa
  have gi := g.trans i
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

theorem drawFrame {D : Ctx (Frame (encBits p) n)} (f : Factors) (e : initial _ _ ⊆ D) :
    Build D (rawCost p f) (Both (Wide p) (CipherW p)) (fun t => raw p f t.1.val) := by
  obtain ⟨L,p1,j,y,w,h⟩ := draw h f
  obtain ⟨M,r,a⟩ := pull Prod.fst p1 (coins.trans e)
  have zv {q : ℕ} {x : Tape (encBits p) → ZMod q} (hx : Z L x) :
      Z M (fun t : Frame (encBits p) n => x t.1) := fun i => via (a := fun t => (x t).val.testBit i) (z := Prod.fst) a (hx i)
  refine ⟨_,r,via (z := Prod.fst) (a := fun t : Tape (encBits p) => (raw p f t.val).isSome) a j,fun t => y t.1,?_,fun t => h t.1⟩
  exact ⟨fun i => zv (w.1 i),fun i j => zv (w.2.1 i j),fun i => zv (w.2.2.1 i),
    fun i j => zv (w.2.2.2.1 i j),fun i j => zv (w.2.2.2.2.1 i j),
    fun i j => zv (w.2.2.2.2.2.1 i j),fun i j => zv (w.2.2.2.2.2.2 i j)⟩

end
end ExpLUTSaved.EncNet
