import ExpLUT.Admission
import ExpLUT.PEMemory
import ExpLUT.ReplayDecode

/-! Serial execution of the PE launch graph. The inputs are already in the
device ABI, including pre-sampled host values and reserved tape bytes. Host
copies and the projection from the setup anchor operate on the published heap.
The final grid uses DecodeBlock, including its 31 inactive lanes. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

namespace Dense

inductive Kind where
  | setup | enc | companion | factor | keyGen | sample | dec
  | switch | digits | mul | product | helper | lut
  deriving DecidableEq, Repr

/-- One stable allocation map. scratch is reused only after synchronization.
branches holds the four offline matrices. online starts with the state row. -/
structure Layout where
  heap : List Alloc
  cfg : Nat
  pk : Nat
  ct : Nat
  key : Nat
  master : Nat
  left : Nat
  secret : Nat
  sample : Nat
  scratch : Nat
  branches : Nat
  online : Nat
  result : Nat
  x₀ : Bool
  x₁ : Bool
  msg : Bool

structure Plan extends Layout where
  kernel : Kind → KDecoded
  fuel : Nat

def pack (ws : List Nat) := ws.foldr (fun x y => x + B*y) 0

def readNat (m : ByteMemory) (a n : Nat) : Option Nat := do
  let bs ← (List.range n).mapM fun j => m (a+j)
  return bs.foldr (fun x y => x.val + 256*y) 0

def put (heap : List Alloc) (m : Bytes) (dst : Nat) (v : Fin 256) : Option Bytes := do
  let l ← location heap dst
  return m.insert l v

def copy (heap : List Alloc) (m : Bytes) (dst src len : Nat) : Option Bytes :=
  (List.range len).foldlM (fun out i => do
    put heap out (dst+i) (← snapshot heap m (src+i))) m

def poly (s : Shape) := 256*s.limbs
def row (s : Shape) := 6*s.limbs*poly s
def matrix (s : Shape) := 2*row s
def anchor (s : Shape) := (s.rows+3*s.limbs)*poly s
def inputSize (s : Shape) :=
  8*(s.limbs+(s.rows+3*s.limbs+1)*s.limbs*16+s.rows*(3*s.limbs)*16)+72
def offlineSize (s : Shape) :=
  48*(32+s.rows*(3*s.limbs)*16+s.rows*s.rows*16)+48
def drawSize (s : Shape) := 128*(2*(s.rows+3*s.limbs)+3*s.limbs+s.limbs)
def status (p : Layout) (s : Shape) :=
  p.sample + 4*inputSize s + offlineSize s + 4*drawSize s + 96 + 16 + 1

def gate (p : Layout) (s : Shape) (t e : Nat) :=
  p.key + 48 + (9*t + 2*e)*matrix s

def output (p : Layout) (s : Shape) (t : Nat) := gate p s t 4
def pkInit (p : Layout) (s : Shape) := p.pk + 2*anchor s + 2*poly s
def ctInit (p : Layout) (s : Shape) := p.ct + anchor s + poly s

def packet (p : Layout) (s : Shape) (stage : Stage) (m : Bytes) (op : Work) :
    Option (Kind × List Nat) := do
  let online := match stage with | .dec => true | _ => false
  let ct := if online then p.ct else 0
  let shift := fun e : Nat => if e = 3 then 2 else e
  let group := fun e => 1 + 8 * shift e
  let branch := fun e => if online then p.online + (1+e)*row s else p.branches + e*matrix s
  let routed := fun t e => if online then p.online + 5*row s else gate p s t e
  let product := fun t e => gate p s t e + matrix s
  let pkg := fun t e => do
    if e = 0 then
      let r ← readNat (snapshot p.heap m) (p.key+4+4*t) 4
      guard (r < 2)
      pure r
    else pure (shift e+1)
  match op with
  | .setup => return (.setup,[p.cfg,p.pk,p.master,p.left])
  | .switch t e =>
    let prev := if e ≠ 0 then branch (e-shift e) else
      if online then p.online else if t = 0 then pkInit p s else output p s (t-1)
    return (.switch,[p.cfg,prev,routed t e,group e])
  | .digits t e => return (.digits,[p.cfg,gate p s t e,p.scratch])
  | .mul t e => return (.mul,[p.cfg,p.pk,ct,p.scratch,← pkg t e])
  | .product t e =>
    let dst := if online then branch e else product t e
    return (.product,[p.cfg,p.pk,ct,p.scratch,routed t e,dst,← pkg t e])
  | .helper t e =>
    let h := if online then ctInit p s + shift e*row s else pkInit p s + shift e*matrix s
    return (.helper,[p.cfg,h,product t e,branch e,online.toNat])
  | .lut t =>
    return (.lut,[p.cfg,p.key,t,if online then 0 else p.branches,
      if online then branch 0 else 0,if online then p.online else output p s t])
  | .factor => return (.factor,[p.sample])
  | .keyGen => return (.keyGen,[p.cfg,p.pk,p.key,p.sample])
  | .sample => return (.sample,[p.cfg,p.sample,p.key])
  | .enc => return (.enc,[p.cfg,p.pk,p.ct,p.secret,p.x₀.toNat+2^32*p.x₁.toNat,p.msg.toNat])
  | .companion => return (.companion,[p.cfg,p.pk,p.ct,p.secret])
  | .dec => return (.dec,[p.cfg,p.pk,p.key,p.ct,p.online,p.result])
  | .decode | .autProbe .. => none

def Kind.label : Kind → String
  | .setup => "peSetup"
  | .switch => "peSwitch"
  | .digits => "peDigits"
  | .mul => "peMul"
  | .product => "peProduct"
  | .helper => "peHelper"
  | .lut => "peLut"
  | .factor => "peFactor"
  | .keyGen => "peKeyGen"
  | .sample => "peSample"
  | .enc => "peEnc"
  | .companion => "peCompanion"
  | .dec => "peDec"

def batch (p : Plan) (kind : Kind) (ws : List Nat) (n : Nat) : Batch :=
  ⟨p.kernel kind,[pack ws,n],(n+31)/32,32,List.range ((n+31)/32*32),p.fuel⟩

/-- Project a coefficient of a freshly published setup anchor by successive
centered divisions. Read the inverses out of the same ring allocation. -/
def down (p : Layout) (s : Shape) (m : Bytes) (a i : Nat) : Option (Array Nat) := do
  let mem := snapshot p.heap m
  let L := s.limbs
  let mut q := #[]
  let mut v := #[]
  for t in [:2*L] do
    let d ← readNat mem (p.cfg+8*t) 8
    let x ← readNat (stored p.heap m) (a+8*(16*t+i)) 8
    guard (d % 2 = 1 ∧ d < 2^31 ∧ x < d)
    q := q.push d
    v := v.push x
  for k in [:L] do
    let t := 2*L-1-k
    let d ← q[t]?
    let r ← v[t]?
    for u in [:t] do
      let mod ← q[u]?
      let x ← v[u]?
      let inv ← readNat mem (p.cfg+(Formula.inverseOffset L t u).toNat) 8
      guard (inv < mod ∧ d*inv%mod = 1)
      let z := x + mod - r%mod + if r > d/2 then d%mod else 0
      v := v.setIfInBounds u (z*inv%mod)
  return v

/-- The input image already contains all setup-independent sampler fields,
including roots, scales, moduli, tape, width and padding mode. Copy the
master trap and project the setup-dependent public matrix into all four rows. -/
def prepare (p : Layout) (s : Shape) (m : Bytes) : Option Bytes := do
  let L := s.limbs
  let A := s.rows+3*L
  let mut out := m
  for j in [:4] do
    let dst := p.sample+j*inputSize s+8*(L+(A+1)*L*16)
    out ← copy p.heap out dst p.master (128*s.rows*3*L)
  for a in [:A] do
    for i in [:16] do
      let v ← down p s m (p.pk+a*poly s) i
      for t in [:L] do
        let x ← v[t]?
        for j in [:4] do
          let dst := p.sample+j*inputSize s+8*(L+(a*L+t)*16+i)
          for k in [:8] do
            out ← put p.heap out (dst+k) (byteOf x k)
  return out

def allSet (p : Layout) (m : Bytes) (a count : Nat) : Bool :=
  (List.range count).all fun i => stored p.heap m (a+i) == some 1

def host (p : Layout) (s : Shape) (m : Bytes) : HostWork → Option Bytes
  | .setupPrepare | .setupFinish | .encPrepare => some m
  | .saveBranch t => copy p.heap m p.branches (gate p s t 0+matrix s) (matrix s)
  | .initCT => copy p.heap m p.online (ctInit p s) (row s)
  | .keyPrepare => prepare p s m
  | .checkFactor => if allSet p m (status p s) 16 then some m else none
  | .checkSample => if allSet p m (status p s+16) 4 then some m else none

abbrev Job := Stage × Action

def stageJobs (s : Shape) (stage : Stage) : List Job := (graph s stage).map (stage,·)
def jobs (s : Shape) : List Job :=
  stageJobs s .setup ++ stageJobs s .keyGen ++ stageJobs s .enc ++ stageJobs s .dec

def beforeDecode (s : Shape) : List Job :=
  stageJobs s .setup ++ stageJobs s .keyGen ++ stageJobs s .enc ++
  (([Action.host .initCT] ++ (List.range s.steps).flatMap (evalStep (3*s.limbs) true)) ++
    [Action.grid .dec 4]).map (Stage.dec,·)

def stepJob (p : Plan) (s : Shape) (m : Bytes) : Job → Option Bytes
  | (_, .host op) => host p.toLayout s m op
  | (st, .grid op n) => do
    let (k,ws) ← packet p.toLayout s st m op
    let b := batch p k ws n
    guard (ws.all (· < B) && b.accepted p.heap)
    (serial b p.heap b.order m).toOption

def phaseBase (p : Layout) (s : Shape) (m : Bytes) : PhaseInput :=
  let mem := snapshot p.heap m
  ⟨p.result,p.ct,p.pk,p.cfg,fun i => word mem (p.cfg+8*i),
    fun i => word mem (p.ct+anchor s+8*i),
    fun i => word mem (p.pk+(2*anchor s+poly s)+8*i),fun _ _ => 0⟩

def executePrefix (p : Plan) (s : Shape) : Option Bytes := do
  guard ((← readNat (snapshot p.heap {}) p.key 4) == s.steps)
  let m ← (beforeDecode s).foldlM (stepJob p s) {}
  guard (rowsReady p.heap m (16*s.limbs) (phaseBase p.toLayout s m))
  return m

def phase (p : Layout) (s : Shape) (m : Bytes) :=
  withRows p.heap m (16*s.limbs) (phaseBase p s m)

/-- The indexed history does not permit skipping a grid, a padded lane, a
branch copy or a status check. Published includes the exact byte fold of
every lane's Lachesis trace. -/
inductive Steps (p : Plan) (s : Shape) : List Job → Bytes → Bytes → Prop
  | nil (m) : Steps p s [] m m
  | cpu {st op tail m n u} : host p.toLayout s m op = some n →
      Steps p s tail n u → Steps p s ((st,.host op) :: tail) m u
  | gpu {st op count tail m n u k ws} : packet p.toLayout s st m op = some (k,ws) →
      ((batch p k ws count).launch p.heap).Admits (p.kernel k) →
      Published (batch p k ws count) p.heap (List.range ((count+31)/32*32)) m n →
      Steps p s tail n u → Steps p s ((st,.grid op count) :: tail) m u

/-- The last wait publishes the Boolean byte from the certified decoder. -/
def Finished (p : Plan) (s : Shape) (m : Bytes) (d : KDecoded)
    (r : Arena) (tr : List Access) (bit : Nat) :=
  jobs s = beforeDecode s ++ [(.dec,.grid .decode 1)] ∧
  Steps p s (beforeDecode s) {} m ∧
  DecodeBlock r (snapshot p.heap m) (phase p.toLayout s m) d tr
    (address p.result (80*(16*s.limbs) : Nat)) bit

private theorem stepsOfFold {p : Plan} {s js m u}
    (ok : List.foldlM (stepJob p s) m js = some u) : Steps p s js m u := by
  induction js generalizing m with
  | nil => exact (show m = u from Option.some.inj ok) ▸ Steps.nil _
  | cons job js ih =>
    rw [List.foldlM_cons] at ok
    cases job with
    | mk st a =>
      cases a with
      | host op =>
        cases h : host p.toLayout s m op with
        | none => simp [stepJob,h] at ok
        | some n => exact .cpu h (ih (by simpa [stepJob,h] using ok))
      | grid op n =>
        cases h : packet p.toLayout s st m op with
        | none => simp [stepJob,h] at ok
        | some pair =>
          obtain ⟨k,ws⟩ := pair
          let b := batch p k ws n
          cases run : serial b p.heap b.order m with
          | error e => simp [stepJob,h,show batch p k ws n = b from rfl,run,guard,Except.toOption] at ok
          | ok next =>
            simp [stepJob,h,show batch p k ws n = b from rfl,run,guard,Except.toOption] at ok
            split at ok
            next bvalid =>
              exact .gpu h (replay_admits bvalid.2) (replay_publish run) (ih ok)
            · contradiction

end Dense
open ExpLUT.Dense

theorem dense_split (s : Shape) :
    jobs s = beforeDecode s ++ [(.dec,.grid .decode 1)] := by
  simp [jobs,beforeDecode,stageJobs,graph,List.append_assoc]

theorem dense_status {p : Layout} {m : Bytes} {a count : Nat}
    (ok : allSet p m a count = true) (i : Nat) (hi : i < count) :
    stored p.heap m (a+i) = some 1 :=
  eq_of_beq (List.all_eq_true.mp ok i (List.mem_range.mpr hi))

theorem dense_prefix {p : Plan} {s : Shape} {m : Bytes}
    (ran : executePrefix p s = some m) :
    Steps p s (beforeDecode s) {} m ∧
    publishRows (snapshot p.heap m) (phase p.toLayout s m) (16*s.limbs) (List.range (8*(16*s.limbs))) =
      snapshot p.heap m := by
  cases v : readNat (snapshot p.heap {}) p.key 4 with
  | none => simp [executePrefix,v] at ran
  | some j =>
    by_cases hj : j = s.steps
    · cases h : (beforeDecode s).foldlM (stepJob p s) {} with
      | none => simp [executePrefix,v,hj,guard,h] at ran
      | some u =>
        by_cases ready : rowsReady p.heap u (16*s.limbs) (phaseBase p.toLayout s u) = true
        · simp [executePrefix,v,hj,guard,h,ready] at ran
          subst u
          exact ⟨Dense.stepsOfFold h,replay_rows ready⟩
        · simp [executePrefix,v,hj,guard,h,ready] at ran
    · simp [executePrefix,v,hj,guard] at ran

namespace Dense

def room (r : Arena) (a n : Nat) :=
  decide (a % 8 = 0 ∧ r.base ≤ a ∧ a + 8*n ≤ r.base+r.size)

/-- Check every byte of one decoder source. Missing bytes fail even when
the corresponding byte of the reconstructed value is zero. -/
def source (r : Arena) (q : PhaseInput) (n : Nat) (m : ByteMemory) (a v : Nat) :=
  room r a 1 && decide (v < B) &&
  (List.range 8).all (fun j => m (a+j) == some (byteOf v j)) &&
  decide (a+8 ≤ q.res ∨ q.res+80*n+8 ≤ a)

def ready (r : Arena) (q : PhaseInput) (n ct pk : Nat) (m : ByteMemory)
    (t : DecodeTail) (table : Int → Nat) :=
  room r q.res (10*n+1) &&
  (List.range n).all (fun i =>
    source r q n m (q.ct+ct+8*i) (q.y i) &&
    source r q n m (q.pk+pk+8*i) (q.z i) &&
    source r q n m (q.ring+8*(i/16)) (q.q i) &&
    decide (q.y i < q.q i ∧ q.z i < q.q i ∧ 2*q.q i < B) &&
    (List.range 4).all (fun j => q.row j i < q.q i)) &&
  t.commands.all (fun cmd => match cmd with
    | .alu .. => true
    | .load _ off => source r q n m (address q.ring off) (table off))

private theorem source_ok {r q n m a v} (ok : source r q n m a v = true) :
    DecodeSource r q n m a v := by
  simp only [source,room,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨aligned,fit⟩,bytes⟩,away⟩ := ok
  exact ⟨aligned,⟨fit,fun j hj => eq_of_beq (List.all_eq_true.mp bytes j
    (List.mem_range.mpr hj))⟩,away⟩

end Dense

theorem dense_ready {r q n ct pk m t table}
    (ok : ready r q n ct pk m t table = true) :
    DecodeBuffers r q n ct pk m t table ∧ PhaseInput.Canonical q n := by
  simp only [ready,Bool.and_eq_true,room,decide_eq_true_eq] at ok
  obtain ⟨⟨space,fields⟩,loads⟩ := ok
  have atField (i : Nat) (hi : i < n) := List.all_eq_true.mp fields i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at atField
  refine ⟨⟨space,fun i hi => Dense.source_ok (atField i hi).1.1.1.1,
      fun i hi => Dense.source_ok (atField i hi).1.1.1.2,
      fun i hi => Dense.source_ok (atField i hi).1.1.2,?_⟩,?_⟩
  · intro d off h
    exact Dense.source_ok (List.all_eq_true.mp loads _ h)
  · intro i hi
    obtain ⟨⟨_,y,z,fit⟩,rows⟩ := atField i hi
    exact ⟨y,z,fit,fun j hj => of_decide_eq_true
      (List.all_eq_true.mp rows j (List.mem_range.mpr hj))⟩

theorem dense_small_crt {p : Plan} {m : Bytes} {r : Arena} {steps : Nat}
    {code : Code} {inv : Nat → Nat → Nat} {v : Nat → Nat} {table : Int → Nat}
    (ran : executePrefix p ⟨4,24,steps⟩ = some m)
    (t : DecodeTail) (h : DecodeData (phase p.toLayout ⟨4,24,steps⟩ m) 4 table inv v)
    (nz : ∀ k, table k % B ≠ 0)
    (hb : code = phaseHead 4 1289 36864 74752 ++ t.body 793 795 5120)
    (exit : code[1289]? = some (none,.exit))
    (hv : t.checked 793 795 (tailMarks 4) = true) (hm : Formula.matchesDecision 4 t = true)
    (fit : (phase p.toLayout ⟨4,24,steps⟩ m).fits)
    (checked : ready r (phase p.toLayout ⟨4,24,steps⟩ m) 64 36864 74752 (snapshot p.heap m) t table = true) :
    Finished p ⟨4,24,steps⟩ m (decodeKernel 4 code) r
      (decodeTrace (phase p.toLayout ⟨4,24,steps⟩ m) 4 36864 74752 5120 t table (crtByte h)) (crtByte h) := by
  obtain ⟨buf,hc⟩ := dense_ready checked
  obtain ⟨path,ready⟩ := dense_prefix ran
  have block := decode_small_memory t h hc nz hb exit hv hm fit buf (.refl _)
  norm_num only [Nat.reduceMul] at ready
  rw [ready] at block
  exact ⟨dense_split _,path,block⟩

theorem dense_noisy_crt {p : Plan} {m : Bytes} {r : Arena} {steps : Nat}
    {code : Code} {inv : Nat → Nat → Nat} {v : Nat → Nat} {table : Int → Nat}
    (ran : executePrefix p ⟨7,126,steps⟩ = some m)
    (t : DecodeTail) (h : DecodeData (phase p.toLayout ⟨7,126,steps⟩ m) 7 table inv v)
    (nz : ∀ k, table k % B ≠ 0)
    (hb : code = phaseHead 7 2652 263424 528640 ++ t.body 1373 8 8960)
    (exit : code[2652]? = some (none,.exit))
    (hv : t.checked 1373 8 (tailMarks 7) = true) (hm : Formula.matchesDecision 7 t = true)
    (fit : (phase p.toLayout ⟨7,126,steps⟩ m).fits)
    (checked : ready r (phase p.toLayout ⟨7,126,steps⟩ m) 112 263424 528640 (snapshot p.heap m) t table = true) :
    Finished p ⟨7,126,steps⟩ m (decodeKernel 7 code) r
      (decodeTrace (phase p.toLayout ⟨7,126,steps⟩ m) 7 263424 528640 8960 t table (crtByte h)) (crtByte h) := by
  obtain ⟨buf,hc⟩ := dense_ready checked
  obtain ⟨path,ready⟩ := dense_prefix ran
  have block := decode_noisy_memory t h hc nz hb exit hv hm fit buf (.refl _)
  norm_num only [Nat.reduceMul] at ready
  rw [ready] at block
  exact ⟨dense_split _,path,block⟩

#print axioms dense_split
#print axioms dense_status
#print axioms dense_prefix
#print axioms dense_ready
#print axioms dense_small_crt
#print axioms dense_noisy_crt
end ExpLUT
