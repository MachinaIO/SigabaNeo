import PE.Impl.RingBTVW.FamilyRegisterClock

/-! Composition of register-sensitive clock certificates. The entry value of a repetition
counter determines its number of rounds even when the body changes that register. -/
namespace AdvancedEncryption.RingBTVW.Family.Register
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Tape.ValVM

/-- A family of length envelopes with a polynomial certificate for its execution clock. -/
def Phase (p : XProg 256) (a b : ℕ → Fin 256 → ℕ) (d : ℕ) : Prop :=
  ∃ t : ℕ → ℕ, PolyCost t d ∧ ∀ n, Ph p (a n) (t n) (b n)

theorem Phase.seq {p q a b c d e} (hp : Phase p a b d) (hq : Phase q b c e) :
    Phase (.seq p q) a c (max d e) := by
  obtain ⟨t,ht,hp⟩ := hp
  obtain ⟨u,hu,hq⟩ := hq
  exact ⟨_, ht.add hu, fun n => (hp n).seq (hq n)⟩

theorem Phase.loop {p a b c d e m} (i : Fin 256)
    (entry : ∀ n, a n ≤ b n) (stable : ∀ n, c n ≤ b n)
    (counter : PolyCost (fun n => a n i) e) (ambient : PolyCost (fun n => supB (b n)) m)
    (body : Phase p b c d) : Phase (.loop i p) a b (e + max m d) := by
  obtain ⟨t,ht,hp⟩ := body
  have round := ((((PolyCost.const 2).mul ambient).add (PolyCost.const 3)).add ht).add (PolyCost.const 1)
  have clock := (counter.mul round).add (PolyCost.const 2)
  refine ⟨_, by simpa only [Nat.zero_add,Nat.max_zero] using clock, fun n => ?_⟩
  apply ph_loop i (entry n)
  intro l hl
  exact ⟨(hp n l hl).1, (hp n l hl).2.trans (stable n)⟩

theorem Phase.branch {p q a b c u d e} (i : Fin 256)
    (left : Phase p a b d) (right : Phase q a c e)
    (join : ∀ n j, max (b n j) (c n j) ≤ u n j) :
    Phase (.ifBit i p q) a u (max d e) := by
  obtain ⟨t,ht,hp⟩ := left
  obtain ⟨v,hv,hq⟩ := right
  exact ⟨_, by simpa only [Nat.max_zero] using (ht.max hv).add (PolyCost.const 1),
    fun n => (ph_ifBit i (hp n) (hq n)).mono le_rfl le_rfl (join n)⟩

/-- Only the instructions which overwrite a register change the length envelope. -/
def written (gateWord : ℕ) : Code → List ℕ → List ℕ
  | .gate d _ _, L => L.set d.val gateWord
  | .cp d s, L => if d = s then L else L.set d.val (gB L s)
  | .clr d, L => L.set d.val 0
  | _, L => L

def atomic : Code → Bool
  | .rep .. | .seq .. | .ifb .. => false
  | _ => true

theorem atom_phase {H P} (cert : StepCert H P) (bs : ℕ → Fin 132 → ℕ)
    (V step Ms : ℕ → ℕ) (L : ℕ → List ℕ) (c : Code) (hc : atomic c = true)
    (hL : ∀ n, (L n).length = 120)
    (h1 : ∀ n, V n ≤ bs n 1) (h2 : ∀ n, V n ≤ bs n 2)
    (htime : ∀ n l, l ≤ bs n → Prog.timeBoundT P l ≤ step n)
    (hlen : ∀ n l, l ≤ bs n → Prog.lenBoundT P l ≤ bs n)
    (hbs : ∀ n t, bs n t ≤ Ms n) (hV : ∀ n, V n ≤ Ms n)
    {ds dw v t m}
    (hs : ∀ i, PolyCost (fun n => bs n i) (ds i))
    (hw : ∀ i, PolyCost (fun n => gB (L n) i) (dw i))
    (hv : PolyCost V v) (ht : PolyCost step t) (hm : PolyCost Ms m) :
    Phase (compileA cert c).toX (fun n => encB (bs n) (V n) (gB (L n)))
      (fun n => encB (bs n) (V n) (gB (written (bs n 0) c (L n))))
      (clockDegree ds v t m dw c) := by
  refine ⟨_, clockDegree_sound hs hw hv ht hm c, fun n => ?_⟩
  apply absC_sound cert (bs n) (V n) (step n) (Ms n) (h1 n) (h2 n) (htime n)
    (hlen n) (hbs n) (hV n) 0 c _ _ _ (hL n)
  cases c <;> simp_all only [atomic, Bool.false_eq_true, absC, written, costC]

/-- A common coefficient lets copy and join preserve inequalities between word degrees. -/
def wordCap (C n d : ℕ) := C * (n+1)^d

/-- A single coefficient bounds finitely many tape families at their individual degrees. -/
theorem uniform_wordCap {k : ℕ} {b : ℕ → Fin k → ℕ} {d : Fin k → ℕ}
    (h : ∀ i, PolyCost (fun n => b n i) (d i)) :
    ∃ C : ℕ, ∀ n i, b n i ≤ wordCap C n (d i) := by
  choose c hc using h
  exact ⟨supB c, fun n i => (hc i n).trans (Nat.mul_le_mul_right _ (le_supB c i))⟩

private theorem wordCap_mono (C n : ℕ) {d e : ℕ} (h : d ≤ e) :
    wordCap C n d ≤ wordCap C n e :=
  Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) h)

def wordList (C n : ℕ) (L : List ℕ) : List ℕ :=
  List.ofFn (fun i : Fin 120 => wordCap C n (gB L i))

@[simp] private theorem wordList_length (C n L) : (wordList C n L).length = 120 := by
  exact List.length_ofFn

@[simp] theorem get_wordList (C n L i) :
    gB (wordList C n L) i = wordCap C n (gB L i) := by
  unfold gB at *
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt : i.val < (wordList C n L).length)]
  simp only [wordList, List.getElem_ofFn, gB]

private theorem words_written (C n : ℕ) {L : List ℕ} (hl : L.length = 120)
    {w d : ℕ} (hw : w ≤ wordCap C n d) (c : Code) (i : Fin 120) :
    gB (written w c (wordList C n L)) i ≤ wordCap C n (gB (written d c L) i) := by
  cases c <;> simp only [written]
  all_goals try split_ifs
  all_goals simp only [gB_set hl, gB_set (wordList_length C n L), get_wordList]
  all_goals try split_ifs
  all_goals first | exact le_rfl | exact hw | exact Nat.zero_le _

/-- The degree analysis uses strong updates in a sequence and a joined envelope at a loop. -/
def flowDegree (ds : Fin 132 → ℕ) (v t m fuel : ℕ) : Code → List ℕ → Option ℕ
  | .rep c b, l => do
    let i ← findInv (absC ds v t m fuel b) fuel l
    let u ← flowDegree ds v t m fuel b i
    return gB l c + max (max m (mxB i)) u
  | .seq p q, l => do
    let (i,_) ← absC ds v t m fuel p l
    return max (← flowDegree ds v t m fuel p l) (← flowDegree ds v t m fuel q i)
  | .ifb _ p q, l => do
    return max (← flowDegree ds v t m fuel p l) (← flowDegree ds v t m fuel q l)
  | c, l => some (clockDegree ds v t m (gB l) c)

structure FlowInputs {H : List ℕ → Prop} {P : Prog 132} (cert : StepCert H P)
    (ds : Fin 132 → ℕ) (v t m C : ℕ) where
  bs : ℕ → Fin 132 → ℕ
  V : ℕ → ℕ
  step : ℕ → ℕ
  Ms : ℕ → ℕ
  first : ∀ n, V n ≤ bs n 1
  second : ∀ n, V n ≤ bs n 2
  time : ∀ n l, l ≤ bs n → Prog.timeBoundT P l ≤ step n
  lengths : ∀ n l, l ≤ bs n → Prog.lenBoundT P l ≤ bs n
  scratch : ∀ n i, bs n i ≤ Ms n
  value : ∀ n, V n ≤ Ms n
  dsBound : ∀ i, PolyCost (fun n => bs n i) (ds i)
  valueBound : PolyCost V v
  timeBound : PolyCost step t
  spaceBound : PolyCost Ms m
  result : ∀ n, bs n 0 ≤ wordCap C n (ds 0)

namespace FlowInputs
variable {H : List ℕ → Prop} {P : Prog 132} {cert : StepCert H P} {ds v t m C}
variable (F : FlowInputs cert ds v t m C)

def envelope (L : List ℕ) (n : ℕ) := encB (F.bs n) (F.V n) (gB (wordList C n L))

theorem mono {L U : List ℕ} (h : ∀ i, gB L i ≤ gB U i) (n : ℕ) :
    F.envelope L n ≤ F.envelope U n := by
  apply encB_mono
  intro i
  simpa using wordCap_mono C n (h i)

theorem sup_bound (L : List ℕ) : PolyCost (fun n => supB (F.envelope L n)) (max m (mxB L)) := by
  apply PolyCost.mono (F.spaceBound.max (show PolyCost (fun n => wordCap C n (mxB L)) (mxB L) from
    ⟨C,fun _ => le_rfl⟩))
  intro n
  apply supB_le_of
  intro i
  simp only [envelope, encB]
  split_ifs
  · exact (F.scratch n _).trans (le_max_left ..)
  · exact (F.value n).trans (le_max_left ..)
  · exact (get_wordList ..).le.trans ((wordCap_mono C n (gB_le_mxB L _)).trans (le_max_right ..))
  · exact Nat.zero_le _

theorem leaf (c : Code) (hc : atomic c = true) (L : List ℕ) (hL : L.length = 120) :
    Phase (compileA cert c).toX (F.envelope L) (F.envelope (written (ds 0) c L))
      (clockDegree ds v t m (gB L) c) := by
  have hw (i : Fin 120) : PolyCost (fun n => gB (wordList C n L) i) (gB L i) :=
    ⟨C,fun n => (get_wordList C n L i).le⟩
  obtain ⟨u,hu,hp⟩ := atom_phase cert F.bs F.V F.step F.Ms _ c hc
    (fun n => wordList_length C n L) F.first F.second F.time F.lengths F.scratch F.value
    F.dsBound hw F.valueBound F.timeBound F.spaceBound
  refine ⟨u,hu,fun n => (hp n).mono le_rfl le_rfl (encB_mono _ _ ?_)⟩
  intro i
  simpa only [get_wordList] using words_written C n hL (F.result n) c i

/-- Soundness of the flow-sensitive degree on every successfully analyzed control-flow path. -/
theorem sound (fuel : ℕ) : ∀ (c : Code) (L U : List ℕ) (T d : ℕ), L.length = 120 →
    absC ds v t m fuel c L = some (U,T) → flowDegree ds v t m fuel c L = some d →
    Phase (compileA cert c).toX (F.envelope L) (F.envelope U) d
  | .rep r p, L, U, T, d, hL, ha, hd => by
    rcases hI : findInv (absC ds v t m fuel p) fuel L with _ | I
    · simp [absC,hI] at ha
    rcases hp : absC ds v t m fuel p I with _ | ⟨W,S⟩
    · simp [absC,hI,hp] at ha
    rcases hg : flowDegree ds v t m fuel p I with _ | e
    · simp [flowDegree,hI,hg] at hd
    simp only [absC,hI,hp,Option.some.injEq,Prod.mk.injEq] at ha
    obtain ⟨rfl,rfl⟩ := ha
    simp [flowDegree,hI,hg] at hd
    subst d
    obtain ⟨hlen,hi,W',S',he,hstable⟩ := findInv_spec _
      (fun l u s hl hu => absC_len ds v t m fuel p l u s hl hu) fuel L I hL hI
    rw [hp] at he
    cases he
    rw [← max_assoc m (mxB I) e]
    apply Phase.loop (tWd r) (F.mono hi) (F.mono (le_of_leB hstable)) _ (F.sup_bound I)
      (sound fuel p I W S e hlen hp hg)
    refine ⟨C, fun n => ?_⟩
    simp only [envelope,encB_tWd,get_wordList,wordCap,le_refl]
  | .seq p q, L, U, T, d, hL, ha, hd => by
    rcases hp : absC ds v t m fuel p L with _ | ⟨I,S⟩
    · simp [absC,hp] at ha
    rcases hq : absC ds v t m fuel q I with _ | ⟨J,R⟩
    · simp [absC,hp,hq] at ha
    rcases hg : flowDegree ds v t m fuel p L with _ | e
    · simp [flowDegree,hp,hg] at hd
    rcases hj : flowDegree ds v t m fuel q I with _ | f
    · simp [flowDegree,hp,hg,hj] at hd
    simp only [absC,hp,hq,Option.some.injEq,Prod.mk.injEq] at ha
    obtain ⟨rfl,rfl⟩ := ha
    simp [flowDegree,hp,hg,hj] at hd
    subst d
    exact (sound fuel p L I S e hL hp hg).seq
      (sound fuel q I J R f (absC_len ds v t m fuel p L I S hL hp) hq hj)
  | .ifb r p q, L, U, T, d, hL, ha, hd => by
    rcases hp : absC ds v t m fuel p L with _ | ⟨I,S⟩
    · simp [absC,hp] at ha
    rcases hq : absC ds v t m fuel q L with _ | ⟨J,R⟩
    · simp [absC,hp,hq] at ha
    rcases hg : flowDegree ds v t m fuel p L with _ | e
    · simp [flowDegree,hg] at hd
    rcases hj : flowDegree ds v t m fuel q L with _ | f
    · simp [flowDegree,hg,hj] at hd
    simp only [absC,hp,hq,Option.some.injEq,Prod.mk.injEq] at ha
    obtain ⟨rfl,rfl⟩ := ha
    simp [flowDegree,hg,hj] at hd
    subst d
    have hi := absC_len ds v t m fuel p L I S hL hp
    have hJ := absC_len ds v t m fuel q L J R hL hq
    apply Phase.branch (tWd r) (sound fuel p L I S e hL hp hg) (sound fuel q L J R f hL hq hj)
    intro n u
    apply max_le
    · exact F.mono (fun x => by rw [gB_jB hi hJ] <;> exact le_max_left ..) n u
    · exact F.mono (fun x => by rw [gB_jB hi hJ] <;> exact le_max_right ..) n u
  | .gate _ _ _, L, U, T, d, hL, ha, hd
  | .mvV _ _, L, U, T, d, hL, ha, hd
  | .mv _ _ _, L, U, T, d, hL, ha, hd
  | .cp _ _, L, U, T, d, hL, ha, hd
  | .drop _ _, L, U, T, d, hL, ha, hd
  | .clr _, L, U, T, d, hL, ha, hd
  | .tl _, L, U, T, d, hL, ha, hd
  | .nop, L, U, T, d, hL, ha, hd => by
    simp only [absC,Option.some.injEq,Prod.mk.injEq] at ha
    obtain ⟨rfl,rfl⟩ := ha
    simp only [flowDegree,Option.some.injEq] at hd
    subst d
    apply F.leaf _ rfl _ hL

theorem checked (fuel : ℕ) (c : Code) (L : List ℕ) (d : ℕ) (hl : L.length = 120)
    (hok : (absC ds v t m fuel c L).isSome = true) (hd : flowDegree ds v t m fuel c L = some d) :
    Phase (compileA cert c).toX (F.envelope L)
      (F.envelope (((absC ds v t m fuel c L).getD ([],0)).1)) d := by
  cases ha : absC ds v t m fuel c L with
  | none => simp [ha] at hok
  | some x => exact F.sound fuel c L x.1 x.2 d hl ha hd

end FlowInputs

open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.RingBTVW.Prog.WB2
open SigabaNeo.Tape.Prog SigabaNeo.Tape.Prog.StepT SigabaNeo.Tape.Sym

set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

/-- Entry degrees indexed by the 120 logical word registers of the top evaluator. -/
def topWordDegree (i : Fin 120) : ℕ := match i.val with
  | 27 | 29 | 102 | 109 | 113 | 118 => 0
  | 44 => 1
  | 12 | 13 | 20 | 56 | 117 => 2
  | 92 | 93 => 4
  | 59 => 6
  | 14 => 16
  | _ => 22

def topEntry : List ℕ := List.ofFn topWordDegree

theorem top_flow_certificate :
    flowDegree (fun _ => 14) 14 36 22 8 fhatFullCR topEntry = some 52 := by decide +kernel

theorem top_has_output :
    (absC (fun _ => 14) 14 36 22 8 fhatFullCR topEntry).isSome = true := by decide +kernel

def topExit := ((absC (fun _ => 14) 14 36 22 8 fhatFullCR topEntry).getD ([],0)).1

attribute [local irreducible] PolyCost in
/-- The actual compiled evaluator, including all nested repetitions, at its entry envelope. -/
theorem top_flow_phase (C : ℕ)
    (hC : ∀ n i, bsT (degree n) (modulusBits n) (digits n) (columns n) i ≤ wordCap C n 14) :
    let bounds n := bsT (degree n) (modulusBits n) (digits n) (columns n)
    let value n := VT (degree n) (modulusBits n) (digits n) (columns n)
    Phase runTR (fun n => encB (bounds n) (value n) (gB (wordList C n topEntry)))
      (fun n => encB (bounds n) (value n) (gB (wordList C n topExit))) 52 := by
  let bounds n := bsT (degree n) (modulusBits n) (digits n) (columns n)
  let value n := VT (degree n) (modulusBits n) (digits n) (columns n)
  have h1 n : bounds n 1 = value n := (top_operands ..).1
  have h2 n : bounds n 2 = value n := (top_operands ..).2
  have hs (i : Fin 132) : PolyCost (fun n => bounds n i) 14 := (stepTape_degree i).1
  let F : FlowInputs (nocert (simStepP ginvTopP)) (fun _ => 14) 14 36 22 C :=
    { bs := bounds, V := value, step := stepTopCost, Ms := fun n => wordCap C n 14
      first := fun n => (h1 n).ge, second := fun n => (h2 n).ge
      time := fun n _ h => stepTop_bound n h
      lengths := fun n l h => ((xsound_simStepP [0,degree n,modulusBits n,digits n,columns n] trivial l h).1).trans
        fun i => aLe_spec _ aLe_out_top i.val
      scratch := hC, value := fun n => (h1 n).ge.trans (hC n 1)
      dsBound := hs, valueBound := by simpa only [h1] using hs 1
      timeBound := stepTop_degree
      spaceBound := (show PolyCost (fun n => wordCap C n 14) 14 from by unfold PolyCost; exact ⟨C,fun _ => le_rfl⟩).weaken (by decide)
      result := fun n => hC n 0 }
  exact F.checked 8 fhatFullCR topEntry 52 (by simp [topEntry]) top_has_output top_flow_certificate

/-- Entry degrees indexed by the 120 logical word registers of the predicate evaluator. -/
def predicateWordDegree (i : Fin 120) : ℕ := match i.val with
  | 102 | 109 | 113 | 118 => 0
  | 74 => 8
  | _ => 22

def predicateEntry : List ℕ := List.ofFn predicateWordDegree

theorem predicate_flow_certificate :
    flowDegree (fun _ => 14) 14 36 22 8 gswFullCR predicateEntry = some 52 := by decide +kernel

theorem predicate_has_output :
    (absC (fun _ => 14) 14 36 22 8 gswFullCR predicateEntry).isSome = true := by decide +kernel

def predicateExit := ((absC (fun _ => 14) 14 36 22 8 gswFullCR predicateEntry).getD ([],0)).1

attribute [local irreducible] PolyCost in
/-- The actual compiled evaluator, including all nested repetitions, at its entry envelope. -/
theorem predicate_flow_phase (C : ℕ)
    (hC : ∀ n i, bsG (degree n) (modulusBits n) (digits n) (columns n) i ≤ wordCap C n 14) :
    let bounds n := bsG (degree n) (modulusBits n) (digits n) (columns n)
    let value n := VG (degree n) (modulusBits n) (digits n) (columns n)
    Phase runGR (fun n => encB (bounds n) (value n) (gB (wordList C n predicateEntry)))
      (fun n => encB (bounds n) (value n) (gB (wordList C n predicateExit))) 52 := by
  let bounds n := bsG (degree n) (modulusBits n) (digits n) (columns n)
  let value n := VG (degree n) (modulusBits n) (digits n) (columns n)
  have h1 n : bounds n 1 = value n := (predicate_operands ..).1
  have h2 n : bounds n 2 = value n := (predicate_operands ..).2
  have hs (i : Fin 132) : PolyCost (fun n => bounds n i) 14 := (stepTape_degree i).2
  let F : FlowInputs (nocert (simStepP ginvGswP)) (fun _ => 14) 14 36 22 C :=
    { bs := bounds, V := value, step := stepGswCost, Ms := fun n => wordCap C n 14
      first := fun n => (h1 n).ge, second := fun n => (h2 n).ge
      time := fun n _ h => stepGsw_bound n h
      lengths := fun n l h => ((xsound_simStepG [0,degree n,modulusBits n,digits n,columns n] trivial l h).1).trans
        fun i => aLe_spec _ aLe_out_gsw i.val
      scratch := hC, value := fun n => (h1 n).ge.trans (hC n 1)
      dsBound := hs, valueBound := by simpa only [h1] using hs 1
      timeBound := stepGsw_degree
      spaceBound := (show PolyCost (fun n => wordCap C n 14) 14 from by unfold PolyCost; exact ⟨C,fun _ => le_rfl⟩).weaken (by decide)
      result := fun n => hC n 0 }
  exact F.checked 8 gswFullCR predicateEntry 52 (by simp [predicateEntry]) predicate_has_output predicate_flow_certificate


end AdvancedEncryption.RingBTVW.Family.Register
