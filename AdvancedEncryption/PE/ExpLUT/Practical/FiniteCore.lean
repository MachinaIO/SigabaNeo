import PE.ExpLUT.Practical.FiniteProtocol
import PE.ExpLUT.Practical.PracticalDispatch
import PE.ExpLUT.Practical.Reduction

/-! Canonical finite stage maps. Each accepted input uses a fixed-length code.
The empty output denotes abort. Predicate tables and attributes are inputs.
Only key generation receives the master trapdoor T. -/
namespace AdvancedEncryption.ExpLUT.Practical.FinitePE

open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject SigabaNeo.Lattices
open Cslib Cslib.Probability Compact PreimageSampling SpectralSampler BlockSampler
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

structure Codec (α : Type) where
  bits : ℕ
  code : FixedEnc α bits

namespace Codec
variable {α β : Type}

def pair (a : Codec α) (b : Codec β) : Codec (α × β) :=
  ⟨_, a.code.prod b.code⟩

def vec (n : ℕ) (a : Codec α) : Codec (Fin n → α) :=
  ⟨_, a.code.fun⟩

def get (a : Codec α) (w : List Bool) : Option α := by
  classical
  exact if h : ∃ x, a.code.enc x = w then some h.choose else none

theorem get_enc (a : Codec α) (x : α) : a.get (a.code.enc x) = some x := by
  unfold get
  split
  · next h => exact congrArg some (a.code.inj h.choose_spec)
  · next h => exact (h ⟨x,rfl⟩).elim

def put (a : Codec α) (x : Option α) := x.elim [] a.code.enc

theorem length_put (a : Codec α) (x : Option α) : (a.put x).length ≤ a.bits := by
  cases x <;> simp [put, a.code.length]

def poly (n m k : ℕ) (hm : 0 < m) (hk : m ≤ 2^k) : Codec (Poly n m) :=
  let _ : NeZero m := ⟨hm.ne'⟩
  vec n ⟨k, (msbEnc k).comap (fun z : ZMod m => ⟨z.val, (ZMod.val_lt z).trans_le hk⟩)
    (fun _ _ h => ZMod.val_injective m (congrArg Fin.val h))⟩

end Codec

variable {p : Params} (H : Fits p)

def narrow : Codec (R p) := Codec.poly p.n p.q _ H.hq H.qBits
def wide : Codec (Big p) := Codec.poly p.n p.Q _ H.hQ H.QBits

def pkCode : Codec (PK p) :=
  let q := narrow H
  let Q := wide H
  ((Q.vec p.mB).vec 2).pair ((q.vec 2).pair (((q.vec (m p)).vec 2).pair
    (((q.vec (helpers p)).vec 2).pair ((q.vec (p.ell*m p)).pair
    ((Q.vec (companions p)).vec 2)))))

def masterCode : Codec (PK p × Trap p) :=
  (pkCode H).pair (((narrow H).vec p.tau).vec p.mBar)

def keyCode : Codec (Key p) := (narrow H).vec p.keyLength

def ctCode : Codec (CT p) :=
  let q := narrow H
  let Q := wide H
  (Q.vec p.mB).pair (q.pair ((q.vec (m p)).pair ((q.vec (helpers p)).pair
    ((q.vec (p.ell*m p)).pair (Q.vec (companions p))))))

def decCode : Codec (PK p × Key p × CT p) :=
  (pkCode H).pair ((keyCode H).pair (ctCode H))

/-- Each uniform coordinate has 128 words. Each CDT coordinate has 128 triples.
Words are represented most significant bit first. -/
def slot (w : List Bool) (start bits : ℕ) := (w.drop start).take bits
def ub := 128*64
def db := FiniteSampler.width

def bounded (w : List Bool) (start modulus : ℕ) : Option ℕ :=
  (List.range 128).findSome? fun i =>
    let a := ofMSB (slot w (start+64*i) 64)
    if a < 2^64 % modulus then none else some (a % modulus)

def rns (n modulus : ℕ) (basis : List ℕ) (w : List Bool) (start : ℕ) :
    Option (Poly n modulus) := do
  let u ← gather fun j : Fin basis.length =>
    gather fun i : Fin n => bounded w (start + (j.val*n+i.val)*ub) (basis.get j)
  return fun i => ∑ j : Fin basis.length,
    let l := basis.get j
    let c := modulus/l
    ((c * ((c : ZMod l)⁻¹).val * u j i : ℕ) : ZMod modulus)

def gaussian (a : IntegerTable.Parameters) (w : List Bool) (start : ℕ) : Option ℤ := by
  classical
  exact if h : IntegerTable.Valid a then
    FiniteSampler.sample (IntegerTable.table a h) (slot w start db)
  else none

def noisePoly (f : Factors) (n modulus : ℕ) (σ : ℚ) (limit : Option ℕ)
    (w : List Bool) (offset : ℕ) : Option (Poly n modulus) :=
  if σ = 0 then some 0 else
    gather fun j : Fin n => do
      let z ← gaussian ⟨0, ⌊σ * IntegerTable.unit⌋₊, f⟩ w (offset + j.val*db)
      if limit.any (fun a => decide (a < z.natAbs)) then none else some (z : ZMod modulus)

def setupBits (p : Params) :=
  p.mBar*p.tau*p.n*db + (p.mBar + 4*p.mB + 2 + 2*m p + 2*helpers p + p.ell*m p +
    4*companions p) * p.qPrimes.length * p.n * ub

def setup (p : Params) (f : Factors) (w : List Bool) : Option (PK p × Trap p) := do
  let T : Trap p ← gather fun i => gather fun j =>
    noisePoly f p.n p.q p.sigmaT none w ((i.val*p.tau+j.val)*p.n*db)
  let start := p.mBar*p.tau*p.n*db
  let step := p.qPrimes.length*p.n*ub
  let q := fun i => rns p.n p.q p.qPrimes w (start+i*step)
  let Q := fun i => rns p.n p.Q (p.qPrimes ++ p.pPrimes) w (start+i*step)
  let left : Left p ← gather fun i => q i.val
  let I : Input p := ⟨left,T,0⟩
  let B : Fin p.mB → R p := Fin.addCases left (right I)
  let A : Anchor p ← gather fun r => gather fun j => do
    let u ← Q (p.mBar+2*(r.val*p.mB+j.val))
    return if r.val = 0 then fun i =>
      u i + (p.p : ZMod p.Q) * ((B j i - down p u i).val : ℕ) else u
  let a := p.mBar+4*p.mB
  let D : Fin 2 → R p ← gather fun j => q (a+j.val)
  let init : Fin 2 → Fin (m p) → R p ← gather fun r => gather fun j =>
    q (a+2+r.val*m p+j.val)
  let b := a+2+2*m p
  let helper : Fin 2 → Fin (helpers p) → R p ← gather fun r => gather fun j =>
    q (b+((j.val/m p)*2+r.val)*m p+j.val%m p)
  let c := b+2*helpers p
  let top : Inputs p ← gather fun j => q (c+j.val)
  let compact : Fin 2 → Fin (companions p) → Big p ← gather fun r => gather fun j =>
    Q (c+p.ell*m p+2*(r.val*companions p+j.val))
  return ((A,D,init,helper,top,compact),T)

def encBits (p : Params) :=
  p.n*ub + if p.sigmaChi = 0 then 0 else
    (p.mB + 1 + m p + helpers p + p.ell*m p + companions p)*p.n*db

def enc (f : Factors) (x : Attr p) (b : Bool) (K : PK p) (w : List Bool) : Option (CT p) := do
  let s : Big p ← gather fun i => do
    let u ← bounded w (i.val*ub) 3
    return (u : ZMod p.Q) - 1
  let atPoly := fun i => p.n*ub + i*p.n*db
  let err := fun i => noisePoly f p.n p.q p.sigmaChi (some p.errorCutoff) w (atPoly i)
  let bigErr := fun i => noisePoly f p.n p.Q p.sigmaChi (some p.errorCutoff) w (atPoly i)
  let A ← gather fun i : Fin p.mB => bigErr i.val
  let msg ← err p.mB
  let init ← gather fun i : Fin (m p) => err (p.mB+1+i.val)
  let a := p.mB+1+m p
  let h ← gather fun i : Fin (helpers p) => err (a+i.val)
  let top ← gather fun i : Fin (p.ell*m p) => err (a+helpers p+i.val)
  let c ← gather fun i : Fin (companions p) => bigErr (a+helpers p+p.ell*m p+i.val)
  return encrypt K x b s (A,msg,init,h,top,c)

def extension (p : Params) := p.keyLength - p.W*p.mB
def columnBits (p : Params) := (2*p.mB+p.tau)*p.n*db
def keyBits (p : Params) := extension p*p.n*db + p.W*columnBits p

def extensionDraw (p : Params) (f : Factors) : FiniteSampler.Draw (Option (Key p)) :=
  ⟨extension p*p.n*db, fun w => gather fun j =>
    if j.val < p.W*p.mB then some 0 else
      noisePoly f p.n p.q p.sigma (some p.keyCutoff) w ((j.val-p.W*p.mB)*p.n*db)⟩

def checkedKey (v : Key p) (a : Fin p.W → Column p) : Option (Key p) := by
  classical
  let k := assemble v a
  exact if ∀ j i, (k j i).valMinAbs.natAbs ≤ p.keyCutoff then some k else none

def anchors (H : Fits p) (P : Profile p) (D : Tables p) (K : PK p)
    (T : Trap p) (F : BP p) (v : Key p) :=
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  FiniteSampler.Draw.rows (finCongr (Fintype.card_fin p.W).symm) (columnBits p)
    fun i => (FiniteSampler.column (target K T F v i) P D).read

def keyGen (H : Fits p) (P : Profile p) (f : Factors) (D : Tables p)
    (F : BP p) (K : PK p) (T : Trap p) : List Bool → Option (Key p) :=
  ((extensionDraw p f).attempt (p.W*columnBits p) fun v w =>
    ((anchors H P D K T F v).read w).bind (checkedKey v)).read

theorem column_bits (H : Fits p) (P : Profile p) (D : Tables p) (I : Input p) :
    let _ : NeZero p.q := ⟨H.hq.ne'⟩
    (FiniteSampler.column I P D).size = columnBits p := by
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  change Fintype.card (Fin (p.mB*p.n))*db + Fintype.card (Coordinate p)*db +
      db * (GPV.schedule p).length = (2*p.mB+p.tau)*p.n*db
  rw [Fintype.card_fin, GPV.schedule_length P.ok]
  simp only [Coordinate, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Params.mB]
  ring

theorem anchors_law (H : Fits p) (P : Profile p) (D : Tables p) (K : PK p)
    (T : Trap p) (F : BP p) (v : Key p) :
    let _ : NeZero p.q := ⟨H.hq.ne'⟩
    (anchors H P D K T F v).law =
      independent fun i => output (target K T F v i) P D := by
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  unfold anchors
  dsimp only
  rw [FiniteSampler.Draw.law_rows]
  apply congrArg independent
  funext i
  rw [← FiniteSampler.column_law, FiniteSampler.Draw.law, column_bits H]

/-- The uniform tape splits into an extension draw and independent columns
conditioned on the extension. Both rejection and the final cutoff propagate. -/
theorem keyGen_law (H : Fits p) (P : Profile p) (f : Factors) (D : Tables p)
    (F : BP p) (K : PK p) (T : Trap p) :
    let _ : NeZero p.q := ⟨H.hq.ne'⟩
    (BitString.uniformList (keyBits p)).map (keyGen H P f D F K T) =
      proceed (extensionDraw p f).law fun v =>
        (independent fun i => output (target K T F v i) P D).map
          (fun a => a.bind (checkedKey v)) := by
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  change ((extensionDraw p f).attempt (p.W*columnBits p) fun v w =>
    ((anchors H P D K T F v).read w).bind (checkedKey v)).law = _
  rw [FiniteSampler.Draw.law_attempt]
  apply congrArg (proceed _)
  funext v
  have size : (anchors H P D K T F v).size = p.W * columnBits p := by
    change Fintype.card (Fin p.W) * columnBits p = _
    rw [Fintype.card_fin]
  rw [← anchors_law H, FiniteSampler.Draw.law, size, PMF.map_comp]
  rfl

def stage {α β : Type} (a : Codec α) (b : Codec β) (n : ℕ)
    (run : α → List Bool → Option β) : Stage where
  inputBound := a.bits
  coinCount := n
  outputBound := b.bits
  eval x w := b.put ((a.get x).bind fun t => run t w)
  bounded _ _ := b.length_put _

theorem stage_eval {α β : Type} (a : Codec α) (b : Codec β) (n : ℕ)
    (run : α → List Bool → Option β) (x : α) (w : List Bool) :
    (stage a b n run).eval (a.code.enc x) w = b.put (run x w) := by
  simp [stage, Codec.get_enc]

def bit : Codec Bool := ⟨1, fun b => [b], by intro x y h; simpa using h, fun _ => rfl⟩
def unitCode : Codec Unit := ⟨0, fun _ => [], fun _ _ _ => Subsingleton.elim _ _, fun _ => rfl⟩

def finCode (n : ℕ) : Codec (Fin n) :=
  ⟨n, (msbEnc n).comap (fun i => ⟨i.val, i.isLt.trans n.lt_two_pow_self⟩)
    (fun _ _ h => Fin.ext (congrArg (@Fin.val (2^n)) h))⟩

abbrev ProgramFields (p : Params) := Fin (p.tMax+1) ×
  (Fin p.tMax → Fin (p.ell+1)) × (Fin p.tMax → Fin p.W → Fin (p.w+1))

def fields (F : BP p) : ProgramFields p :=
  (⟨F.depth,Nat.lt_succ_of_le F.bound⟩,
   fun i => if h : i.val < F.depth then (F.read ⟨_,h⟩).castSucc else 0,
   fun i j => if h : i.val < F.depth then (F.table ⟨_,h⟩ j).castSucc else 0)

theorem fields_injective : Function.Injective (fields (p := p)) := by
  rintro ⟨d,h,b,r,t⟩ ⟨d',h',b',r',t'⟩ eq
  have hd : d = d' := congrArg (fun x => x.1.val) eq
  subst d'
  have hr : r = r' := by
    funext i
    have e := congrArg (fun x => x.2.1 ⟨i.val,i.isLt.trans_le b⟩) eq
    simpa [fields, i.isLt] using e
  have ht : t = t' := by
    funext i j
    have e := congrArg (fun x => x.2.2 ⟨i.val,i.isLt.trans_le b⟩ j) eq
    simpa [fields, i.isLt] using e
  subst r'
  subst t'
  rfl

def bpCode (p : Params) : Codec (BP p) :=
  let c := (finCode (p.tMax+1)).pair (((finCode (p.ell+1)).vec p.tMax).pair
    (((finCode (p.w+1)).vec p.W).vec p.tMax))
  ⟨_, c.code.comap fields fields_injective⟩

def attrCode (p : Params) : Codec (Attr p × Bool) :=
  ((finCode p.alphabet).vec p.ell).pair bit

def core (H : Fits p) (P : Profile p) (f : Factors) (D : Tables p) : Core p where
  setup := stage unitCode (masterCode H) (setupBits p) fun _ => setup p f
  keyGen := stage ((masterCode H).pair (bpCode p)) (keyCode H) (keyBits p)
    fun a => keyGen H P f D a.2 a.1.1 a.1.2
  enc := stage ((pkCode H).pair (attrCode p)) (ctCode H) (encBits p)
    fun a => enc f a.2.1 a.2.2 a.1
  dec := stage ((decCode H).pair (bpCode p)) bit 0
    fun a _ => some (decrypt H a.1.1 a.2 a.1.2.1 a.1.2.2)
  deterministic := rfl

def wiring (H : Fits p) (F : BP p) (x : Attr p) (b : Bool) : Core.Wiring where
  setupInput := []
  keyInput a := a ++ (bpCode p).code.enc F
  encInput a := a.take (pkCode H).bits ++ (attrCode p).code.enc (x,b)
  decInput a k t := (a.take (pkCode H).bits ++ (k ++ t)) ++ (bpCode p).code.enc F

variable (P : Profile p) (f : Factors) (D : Tables p) (F : BP p) (x : Attr p) (b : Bool)

theorem valid : (wiring H F x b).Valid (core H P f D) := by
  constructor
  · exact le_rfl
  · intro a ha
    change (a ++ (bpCode p).code.enc F).length ≤ (masterCode H).bits + (bpCode p).bits
    rw [List.length_append, FixedEnc.length]
    exact Nat.add_le_add_right (Stage.length_of_mem_law _ ha) _
  · intro a _
    change ((a.take (pkCode H).bits) ++ (attrCode p).code.enc (x,b)).length ≤
      (pkCode H).bits + (attrCode p).bits
    rw [List.length_append, FixedEnc.length]
    exact Nat.add_le_add_right (List.length_take_le _ _) _
  · intro a _ k hk t ht
    change ((a.take (pkCode H).bits ++ (k ++ t)) ++ (bpCode p).code.enc F).length ≤
      (pkCode H).bits + ((keyCode H).bits + (ctCode H).bits) + (bpCode p).bits
    rw [List.length_append, List.length_append, List.length_append, FixedEnc.length]
    exact Nat.add_le_add_right (Nat.add_le_add (List.length_take_le _ _)
      (Nat.add_le_add (Stage.length_of_mem_law _ hk) (Stage.length_of_mem_law _ ht))) _

theorem joint :
    (core H P f D).tmJoint (wiring H F x b) = (core H P f D).joint (wiring H F x b) :=
  Core.joint_run _ _ (valid H P f D F x b)

theorem tm_authorized (K : PK p) (k : Key p) (C : CT p) (e : Evidence p)
    (auth : F.result x = 0) (rows : (audit K F k C e).Encoded (F.result x) b)
    (budget : let _ : NeZero p.q := ⟨H.hq.ne'⟩
              cnorm (audit K F k C e).residual < (p.q+2)/4) :
    (core H P f D).tmDec.run (((decCode H).pair (bpCode p)).code.enc ((K,k,C),F)) =
      PMF.pure [b] := by
  rw [Core.tmDec_run _ _ (le_of_eq (((decCode H).pair (bpCode p)).code.length _))]
  change PMF.pure ((stage ((decCode H).pair (bpCode p)) bit 0
    (fun a _ => some (decrypt H a.1.1 a.2 a.1.2.1 a.1.2.2))).eval
    (((decCode H).pair (bpCode p)).code.enc ((K,k,C),F)) []) = _
  rw [stage_eval]
  change PMF.pure [decrypt H K F k C] = _
  rw [authorized H K F x b k C e auth rows budget]

/-- Transport the hybrid bound to the actual machine transcript under the
original adaptive alignment obligations. -/
theorem reduction {ι : Type} (S : Schedule ι) (θ : ι) (n : ℕ)
    (view : Core.Transcript → List Bool) (ideal : PMF (List Bool)) (A B R : Machine)
    (e g : ℝ)
    (h : Alignment S θ n (((core H P f D).joint (wiring H F x b)).map view) ideal A B R e g) :
    (Problem.decision (((core H P f D).tmJoint (wiring H F x b)).map view) ideal).gain A ≤
      5 * (e^2 + (edge S θ n .hintCircular).gain B + (edge S θ n .smallSigma).gain B +
        (edge S θ n .circularQ).gain R + g^2) := by
  rw [joint]
  exact hybrid_gain S θ n h

#print axioms Codec.get_enc
#print axioms Codec.length_put
#print axioms column_bits
#print axioms anchors_law
#print axioms keyGen_law
#print axioms stage_eval
#print axioms fields_injective
#print axioms valid
#print axioms joint
#print axioms tm_authorized
#print axioms reduction
end
end AdvancedEncryption.ExpLUT.Practical.FinitePE
