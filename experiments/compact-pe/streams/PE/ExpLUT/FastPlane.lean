import PE.ExpLUT.FFTControl
import PE.ExpLUT.BitPlanes
import PE.ExpLUT.FlatFFT

/-!
# One address plane from a word-valued bit position

Reset the doubled stride to one at round d, numbering rounds from one.
For d = 0 the initial unit already supplies the reset. The countdown runs
in the residue ring and cannot hit zero twice. Reuse it as a scaled
address in the only sweep, whose digit parameter is always lgF.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FastPlane
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Stripes Stripes.Grid
open Sweep (Bounds)

variable {D : Dims} {κ r R v d i j : ℕ} {p : Plan} {e : Env} {s t : Bank D}

def grow : Node := .seq [
  sub (ptr "Q") (ptr "Q") (ptr "U"),
  add (ptr "B") (ptr "B") (ptr "B"),
  .select (ptr "B") (ptr "Q") (ptr "B") (ptr "U")]

def power : Node := .seq [
  .copy (ptr "B") (ptr "U") 1,
  .copy (ptr "Q") (ptr "mid") 1,
  .loop "scaleBit" "lgF" grow]

private def exponent (j d : ℕ) := if j < d then j else j-d

private structure State (s t : Bank D) (d j : ℕ) : Prop where
  frame : Preserves s t ["B","Q"]
  restB : Inside (s "B") (t "B") 0 1
  restQ : Inside (s "Q") (t "Q") 0 1
  count : t "Q" 0 = (d : ZMod D.q) - j
  stride : t "B" 0 = (2 : ZMod D.q)^exponent j d

private theorem grow_run (hk : e "K" = D.K) (hu : s "U" 0 = 1)
    (hd : d < D.q) (hj : j+1 < D.q) (h : State s t d j) :
    ∃ u, Runs D κ p e grow t u ∧ State s u d (j+1) := by
  have fq : FitsRef D κ p e (ptr "Q") := local_fits (by decide)
  have fb : FitsRef D κ p e (ptr "B") := local_fits (by decide)
  have fu : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  have unit : t "U" 0 = 1 := by rw [h.frame _ (by decide),hu]
  let a := put t "Q" 0 (t "Q" 0 - t "U" 0)
  let m := put a "B" 0 (a "B" 0 + a "B" 0)
  let u := put m "B" 0 (if m "Q" 0 = 0 then m "U" 0 else m "B" 0)
  have ra : Runs D κ p e (sub (ptr "Q") (ptr "Q") (ptr "U")) t a :=
    Runs.sub hk fq fq fu
  have rm : Runs D κ p e (add (ptr "B") (ptr "B") (ptr "B")) a m :=
    Runs.add hk fb fb fb
  have ru : Runs D κ p e (.select (ptr "B") (ptr "Q") (ptr "B") (ptr "U")) m u :=
    Runs.sel fb fq fb fu
  have count : m "Q" 0 = (d : ZMod D.q) - ↑(j+1) := by
    simp [m,a,put,h.count,unit,sub_sub]
  have hit : m "Q" 0 = 0 ↔ d = j+1 := by
    rw [count,sub_eq_zero]
    refine ⟨fun eq => ?_,fun eq => by rw [eq]⟩
    have := congrArg ZMod.val eq
    rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt hj] at this
  refine ⟨u,.cons ra (.cons rm (.cons ru .nil)),?_,?_,?_,?_,?_⟩
  · intro x hx
    have f := h.frame x hx
    simp at hx
    simp [u,m,a,put,hx,f]
  · intro i hi
    simp [u,m,a,put,show i ≠ 0 by omega,h.restB i hi]
  · intro i hi
    simp [u,m,a,put,show i ≠ 0 by omega,h.restQ i hi]
  · simpa [u,put] using count
  · simp only [u,put,Function.update_self]
    by_cases eq : d = j+1
    · rw [ite_eq_left (hit.mpr eq)]
      simp [m,a,put,unit,exponent,eq]
    · have step : exponent (j+1) d = exponent j d + 1 := by
        unfold exponent
        split_ifs <;> omega
      rw [ite_eq_right (mt hit.mp eq),step,pow_succ,mul_two]
      simp [m,a,put,h.stride]

/-- The scalar generator works for any round count below q, including zero. -/
theorem power_run_full (hk : e "K" = D.K) (hr : e "lgF" = R) (hq : R < D.q)
    (hu : s "U" 0 = 1) (word : s "mid" 0 = ↑d) (hd : d ≤ R) :
    ∃ t, Runs D κ p e power s t ∧ Preserves s t ["B","Q"] ∧
      t "B" 0 = (2 : ZMod D.q)^(R-d) ∧ Inside (s "B") (t "B") 0 1 ∧
      Inside (s "Q") (t "Q") 0 1 := by
  let a := put s "B" 0 (s "U" 0)
  let m := put a "Q" 0 (a "mid" 0)
  have ra : Runs D κ p e (.copy (ptr "B") (ptr "U") 1) s a :=
    Runs.copy_one (local_fits (by decide)) (local_fits (by decide))
  have rm : Runs D κ p e (.copy (ptr "Q") (ptr "mid") 1) a m :=
    Runs.copy_one (local_fits (by decide)) (local_fits (by decide))
  have init : State s m d 0 := by
    refine ⟨?_,?_,?_,by simp [m,a,put,word],by simp [m,a,put,exponent,hu]⟩
    · intro x hx
      simp at hx
      simp [m,a,put,hx]
    · intro i hi
      simp [m,a,put,show i ≠ 0 by omega]
    · intro i hi
      simp [m,a,put,show i ≠ 0 by omega]
  obtain ⟨t,rt,h⟩ := Runs.loop_inv (κ := κ) (p := p) (i := "scaleBit")
    (I := fun j u => State s u d j) (sz := "lgF") hr init (fun j hj _ h =>
      grow_run (by simp [bindVar,hk]) hu (hd.trans_lt hq) (lt_of_le_of_lt hj hq) h)
  exact ⟨t,.cons ra (.cons rm (.cons rt .nil)),h.frame,
    by simpa [exponent,not_lt.mpr hd] using h.stride,h.restB,h.restQ⟩

theorem power_run (hk : e "K" = D.K) (hr : e "lgF" = R) (hq : R < D.q)
    (hu : s "U" 0 = 1) (word : s "mid" 0 = ↑d) (hd : d ≤ R) :
    ∃ t, Runs D κ p e power s t ∧ Preserves s t ["B","Q"] ∧
      t "B" 0 = (2 : ZMod D.q)^(R-d) := by
  obtain ⟨t,rt,f,h,_⟩ := power_run_full (κ := κ) (p := p) hk hr hq hu word hd
  exact ⟨t,rt,f,h⟩

def step : Node := .seq [
  .call ⟨WideDigit,WideDigit.tm⟩ ["K",1,"lgF"] [ptr "Q"] [cell "H"],
  add (ptr "Q") (ptr "Q") (ptr "B")]

def sweep : Node := .seq [
  sub (ptr "Q") (ptr "U") (ptr "U"),
  .loop "c" "F" step]

def node : Node := .seq [power,sweep]
def changes := ["B","Q","H"]

theorem digit (b : Bounds D p e r R v) (hd : d ≤ R) (hi : i < 2^R) :
    (slice 1 R ((i : ZMod D.q) * 2^(R-d)).val : ZMod D.q) = BitPlanes.plane D d i := by
  have fits : i * 2^(R-d) < D.q := by
    have h := Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos (R-d))
    rw [← pow_add] at h
    have room := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show R+(R-d)+1 ≤ D.K by have := b.small; omega)
    rw [pow_succ] at room
    unfold Dims.q
    omega
  have bit := FlatFFT.bit_high (Nat.two_pow_pos (R-d)) (Nat.sub_le R d) i
  rw [add_zero,show R-(R-d) = d by omega] at bit
  rw [← Nat.cast_ofNat (R := ZMod D.q) (n := 2),← Nat.cast_pow,← Nat.cast_mul,
    BitPlanes.digit fits]
  simp only [BitPlanes.plane,BitPlanes.mask,bit]

private theorem step_run (b : Bounds D p e r R v) (hd : d ≤ R) (hi : i < 2^R)
    (hb : s "B" 0 = (2 : ZMod D.q)^(R-d)) (hq : s "Q" 0 = ↑i * (2 : ZMod D.q)^(R-d)) :
    Runs D κ p (bindVar e "c" i) step s
      (put (put s "H" i (BitPlanes.plane D d i)) "Q" 0 (↑(i+1) * (2 : ZMod D.q)^(R-d))) := by
  let a := bindVar e "c" i
  have hk := (b.bind "c" i).k
  have fb : FitsRef D κ p a (ptr "B") := local_fits (by decide)
  have fq : FitsRef D κ p a (ptr "Q") := local_fits (by decide)
  have idx : (cell "H").idx.eval κ a = i := by simp [cell,Index.eval,Size.eval,a,bindVar]
  have fh : FitsRef D κ p a (cell "H") := by
    unfold FitsRef
    rw [idx]
    exact ⟨hi.trans_le (b.toRoom.fits (by decide : "H" ∈ localNames)), by decide⟩
  have rd := Runs.bit (s := s) (i := "lgF") hk fh fq
  rw [Stripes.set,idx,show Size.eval κ a "lgF" = R from (b.bind "c" i).address,
    show get s κ a (ptr "Q") = ↑i * (2 : ZMod D.q)^(R-d) from hq,digit b hd hi] at rd
  let m := put s "H" i (BitPlanes.plane D d i)
  have rm : Runs D κ p a (add (ptr "Q") (ptr "Q") (ptr "B")) m
      (put m "Q" 0 (m "Q" 0 + m "B" 0)) := Runs.add hk fq fq fb
  have next : m "Q" 0 + m "B" 0 = ↑(i+1) * (2 : ZMod D.q)^(R-d) := by
    simp [m,put,hq,hb,add_mul]
  rw [next] at rm
  exact .cons rd (.cons rm .nil)

theorem sweep_run (b : Bounds D p e r R v) (hd : d ≤ R)
    (hb : s "B" 0 = (2 : ZMod D.q)^(R-d)) :
    ∃ t, Runs D κ p e sweep s t ∧ Preserves s t ["Q","H"] ∧
      Has (t "H") 0 (2^R) (BitPlanes.plane D d) ∧ Inside (s "H") (t "H") 0 (2^R) ∧
      Inside (s "Q") (t "Q") 0 1 ∧ t "Q" 0 = (2 : ZMod D.q)^R * 2^(R-d) := by
  have fu : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  have rz := Runs.sub (s := s) b.k (local_fits (b := "Q") (by decide)) fu fu
  rw [sub_self] at rz
  let I := fun i (t : Bank D) => Preserves s t ["Q","H"] ∧
    Has (t "H") 0 i (BitPlanes.plane D d) ∧ Inside (s "H") (t "H") 0 i ∧
    Inside (s "Q") (t "Q") 0 1 ∧ t "Q" 0 = ↑i * (2 : ZMod D.q)^(R-d)
  have init : I 0 (put s "Q" 0 0) := by
    refine ⟨(put_frame _ _ _ _).more (by simp),fun _ h => by omega,?_,?_,by simp [put]⟩
    · intro j _
      simp [put]
    · intro j hj
      simp [put,show j ≠ 0 by omega]
  have advance : ∀ i < 2^R, ∀ t, I i t →
      ∃ u, Runs D κ p (bindVar e "c" i) step t u ∧ I (i+1) u := by
    rintro i hi t ⟨f,out,tail,rest,hq⟩
    refine ⟨_,step_run b hd hi (by rw [f _ (by decide),hb]) hq,?_,?_,?_,?_,by simp [put]⟩
    · intro x hx
      have fx := f x hx
      simp at hx
      simp [put,hx,fx]
    · intro j hj
      by_cases h : j = i
      · simp [put,h]
      · simpa [put,h] using out j (by omega)
    · intro j hj
      simp [put,show j ≠ i by omega,tail j (by omega)]
    · intro j hj
      simp [put,show j ≠ 0 by omega,rest j hj]
  obtain ⟨t,rt,f,out,tail,rest,hq⟩ := Runs.loop_inv (I := I) (sz := "F") b.f init advance
  exact ⟨t,.cons rz (.cons rt .nil),f,out,tail,rest,by simpa using hq⟩

/-- Both scratch buffers are free above index zero. H is free beyond the plane. -/
structure Result (s t : Bank D) (R d : ℕ) : Prop where
  frame : Preserves s t changes
  data : Has (t "H") 0 (2^R) (BitPlanes.plane D d)
  tail : Inside (s "H") (t "H") 0 (2^R)
  restB : Inside (s "B") (t "B") 0 1
  restQ : Inside (s "Q") (t "Q") 0 1
  stride : t "B" 0 = (2 : ZMod D.q)^(R-d)
  cursor : t "Q" 0 = (2 : ZMod D.q)^R * 2^(R-d)

theorem Result.words (h : Result s t R d) (hi : i < 2^R) :
    (t "H" i).val = (i.testBit d).toNat := by
  have he := h.data i hi
  rw [zero_add] at he
  rw [he]
  exact BitPlanes.canonical D _ _

theorem runs_full (b : Bounds D p e r R v) (hu : s "U" 0 = 1)
    (word : s "mid" 0 = ↑d) (hd : d ≤ R) :
    ∃ t, Runs D κ p e node s t ∧ Result s t R d := by
  obtain ⟨a,ra,fa,stride,ba,qa⟩ := power_run_full (κ := κ) (p := p) b.k b.address
    (Nat.lt_two_pow_self.trans b.space) hu word hd
  obtain ⟨t,rt,ft,out,tail,qt,cursor⟩ := sweep_run (κ := κ) b hd stride
  exact ⟨t,.cons ra (.cons rt .nil),(fa.chain ft).more (by simp [changes]),out,
    by rwa [← fa "H" (by decide)],by rw [ft "B" (by decide)]; exact ba,
    qa.trans qt,by rw [ft "B" (by decide),stride],cursor⟩

/-- The usual allocation hypothesis is accepted for compatibility with
switch callers. The capacity in Bounds already suffices for this node. -/
theorem runs (b : Bounds D p e r R v) (_alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (word : s "mid" 0 = ↑d) (hd : d ≤ R) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "H") 0 (2^R) (BitPlanes.plane D d) := by
  obtain ⟨t,rt,h⟩ := runs_full (κ := κ) b hu word hd
  exact ⟨t,rt,h.frame,h.data⟩

/-- Lower the bank proof through the existing execution semantics. -/
theorem execute {S : ℕ} {m : Type → Type} [Monad m] [Alternative m]
    [LawfulMonad m] [LawfulFailure m] {H : Handler m}
    (buf : BuffersOK S) (hc : H.coins 0 = pure [])
    (b : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (word : s "mid" 0 = ↑d) (hd : d ≤ R) :
    ∃ t, Realizes S κ H p e node s t ∧ Preserves s t changes ∧
      Has (t "H") 0 (2^R) (BitPlanes.plane D d) := by
  obtain ⟨t,run,f,out⟩ := runs (κ := κ) b alloc hu word hd
  exact ⟨t,lower_runs copy_bank (binary_bank read_bank write_bank)
    (digit_bank read_bank write_bank) (select_bank read_bank write_bank) buf hc run b.k rfl,f,out⟩

namespace Cost

/-- Only the result is a vector. The two scratch words need no initialization. -/
def program (S : ℕ) : Implementation where
  name := "Address plane from a word"
  sizes := [("K",width S),("F",Sweep.total S),("lgF",Sweep.addrBits S),
    ("choices",Sweep.bound S),("e",BitPlanes.Cost.exponent S)]
  buffers := [⟨"U",1,"K"⟩,⟨"mid",1,"K"⟩,⟨"B",1,"K"⟩,⟨"Q",1,"K"⟩,⟨"H","F","K"⟩]
  algorithms := [⟨"FastPlane",["U","mid"],["H"],node⟩]

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

-- The kernel checks the circuit reductions by reflexivity, as in WordShift.
theorem valid (S : ℕ) : (program S).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

theorem ready {S : ℕ} (hs : 0 < S) (κ : ℕ) :
    Bounds (dims S κ) (Sweep.arena S κ) ((program S).sizeEnv κ)
      (ringExp S κ) (Sweep.R S κ) (Sweep.splits S κ) ∧
      2^(Sweep.R S κ) ≤ span (Sweep.arena S κ) :=
  ⟨Bounds.of_dims hs rfl rfl rfl rfl rfl,(Sweep.span_arena S κ).symm.le⟩

theorem standalone {S : ℕ} (hs : 0 < S) {s : Bank (dims S κ)}
    (hu : s "U" 0 = 1) (word : s "mid" 0 = ↑d) (hd : d ≤ Sweep.R S κ) :
    ∃ t, Runs (dims S κ) κ (Sweep.arena S κ) ((program S).sizeEnv κ) node s t ∧
      Preserves s t changes ∧ Has (t "H") 0 (Sweep.L S κ) (BitPlanes.plane (dims S κ) d) :=
  runs (ready hs κ).1 (ready hs κ).2 hu word hd

def scalar (K R : Size) : Size :=
  let ar := K+(K+K+K)
  let sel := K+K+K+K
  K+(K+R*((ar+(ar+sel))+1))

def expanded (F K R : Size) : Size :=
  let ar := K+(K+K+K)
  let dig := (K+1+(R+1*R))+(K+K)
  scalar K R + (ar+F*((dig+ar)+(1+2*K)))

theorem power_expanded (S : ℕ) :
    power.work (program S) = scalar (width S) (Sweep.addrBits S) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem work_expanded (S : ℕ) :
    node.work (program S) = expanded (Sweep.total S) (width S) (Sweep.addrBits S) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem latency (S : ℕ) : node.latency (program S) = node.work (program S) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem coins (S : ℕ) : node.coins (program S) = 0 := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem power_work (S κ : ℕ) :
    let K := (dims S κ).K
    (power.work (program S)).evalK κ = 2*K + Sweep.R S κ*(12*K+1) := by
  rw [power_expanded]
  suffices ∀ K R : Size, (scalar K R).evalK κ =
      2*K.evalK κ + R.evalK κ*(12*K.evalK κ+1) from
    this (width S) (Sweep.addrBits S)
  intro K R
  simp only [scalar,Size.evalK,Size.eval]
  ring

theorem exact_work (S κ : ℕ) :
    let K := (dims S κ).K
    let F := Sweep.L S κ
    let R := Sweep.R S κ
    (node.work (program S)).evalK κ = 6*K + R*(12*K+1) + F*(9*K+2+2*R) := by
  rw [work_expanded]
  suffices ∀ F K R : Size, (expanded F K R).evalK κ =
      6*K.evalK κ + R.evalK κ*(12*K.evalK κ+1) + F.evalK κ*(9*K.evalK κ+2+2*R.evalK κ) from
    this (Sweep.total S) (width S) (Sweep.addrBits S)
  intro F K R
  simp only [expanded,scalar,Size.evalK,Size.eval]
  ring

private theorem overhead (hr : 8 ≤ R) : 2*(6+13*R) ≤ 2^R := by
  induction R,hr using Nat.le_induction with
  | base => decide
  | succ j _ ih => rw [pow_succ]; omega

/-- Scalar setup and the digit-position terms each cost at most half FK. -/
theorem bounds (S κ : ℕ) :
    let K := (dims S κ).K
    let F := Sweep.L S κ
    9*F*K ≤ (node.work (program S)).evalK κ ∧
      (node.work (program S)).evalK κ ≤ 10*F*K := by
  rw [exact_work]
  let K := (dims S κ).K
  let F := Sweep.L S κ
  let R := Sweep.R S κ
  have hr : 8 ≤ R := by unfold R Sweep.R Sweep.splits; omega
  have hk : 4*R+6+1 < K := Sweep.signed_room S κ
  have h1 := Nat.mul_le_mul_right K (show 2*(6+13*R) ≤ F from overhead hr)
  have h2 := Nat.mul_le_mul_left F (show 2*(2+2*R) ≤ K by omega)
  have h3 := Nat.mul_le_mul_left R (show 1 ≤ K by omega)
  change 9*F*K ≤ 6*K+R*(12*K+1)+F*(9*K+2+2*R) ∧
    6*K+R*(12*K+1)+F*(9*K+2+2*R) ≤ 10*F*K
  ring_nf at h1 h2 h3 ⊢
  omega

theorem work_le (S κ : ℕ) : (node.work (program S)).evalK κ ≤
    10*Sweep.L S κ*(dims S κ).K := (bounds S κ).2

theorem reported_order (S : ℕ) : (node.work (program S)).order = some ⟨3,3⟩ := by
  rw [work_expanded]
  unfold Sweep.total Sweep.addrBits Sweep.bound
  generalize addr S = n
  cases n <;> run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem order (S : ℕ) : IsTheta (node.work (program S)).evalK ⟨3,3⟩ :=
  Size.order_sound (reported_order S)

/-- Implementation.report sums the five call sites once each, outside the loop factors. -/
def siteSum (K R : Size) := K+K+K+(K+1+(R+1*R))+K

private theorem report_eq (S : ℕ) :
    (program S).report = [("FastPlane",node.metrics (program S),
      ⟨(node.work (program S)).order,(node.latency (program S)).order,
        (siteSum (width S) (Sweep.addrBits S)).order⟩)] := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem report (S : ℕ) :
    (program S).report = [("FastPlane",node.metrics (program S),
      ⟨some ⟨3,3⟩,some ⟨3,3⟩,some ⟨1,1⟩⟩)] := by
  have sites : (siteSum (width S) (Sweep.addrBits S)).order = some ⟨1,1⟩ := by
    unfold Sweep.addrBits Sweep.bound
    generalize addr S = n
    cases n <;> run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)
  rw [report_eq,latency,reported_order,sites]

end Cost

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FastPlane
