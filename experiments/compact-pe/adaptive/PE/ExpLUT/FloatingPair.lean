import PE.ExpLUT.FFTColumn
import PE.ExpLUT.MergeScan

/-!
# Butterfly broadcasts with a word-valued column width

Q is a snapshot of X. For each physical bit I, A is a shifted copy of Q.
The inner scan reads both windows and computes the direction digit in a
scalar. The same countdown selects both outputs. No reference uses a
word-valued address, even when the requested bit is outside the arena.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FloatingPair

open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid
open Sweep (Bounds)
open MergeScan (broadcast)

variable {D : Dims} {κ r R v w j i k : ℕ} {p : Plan} {e : Env}
  {s t : Bank D} {x : Mem D}

def changes := ["X","Y","B","H","Q","tmp","A","V","J"]

theorem local_changes : ∀ b ∈ changes, b ∈ localNames := by
  simp [changes,localNames]

private def touched := ["X","Y","B","H","V"]

private theorem lane_run (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (index : e "I" = i) (hi : i < R) (hk : k < 2^R)
    (hu : s "U" 0 = 1) (count : s "B" 0 = ↑k) :
    let bit := BitPlanes.plane D i k
    let lo := if bit = 0 then s "Q" k else s "A" k
    let up := if bit = 0 then s "Q" (2^i+k) else s "Q" k
    ∃ t, Runs D κ p (bindVar e "c" k) lane s t ∧ Preserves s t touched ∧
      t "B" 0 = ↑(k+1 : ℕ) ∧
      t "Y" = Function.update (s "Y") k (if s "tmp" 0 = 0 then lo else s "Y" k) ∧
      t "X" = Function.update (s "X") k (if s "tmp" 0 = 0 then up else s "X" k) := by
  let env := bindVar e "c" k
  have key := (h.bind "c" k).k
  have addr (z : String) : (cell z).idx.eval κ env = k := by
    simp [env,cell,Index.eval,Size.eval,bindVar]
  have ahead : (cell "Q" "c" offset).idx.eval κ env = 2^i+k := by
    simp [env,offset,cell,Index.eval,Size.eval,bindVar,index]
  have fit (z : String) (hz : z ∈ localNames) : FitsRef D κ p env (cell z) := by
    unfold FitsRef
    rw [addr]
    exact ⟨hk.trans_le (h.toRoom.fits hz),by decide⟩
  have far : FitsRef D κ p env (cell "Q" "c" offset) := by
    have dist : 2^i < 2^R := Nat.pow_lt_pow_right (by decide) hi
    unfold FitsRef
    rw [ahead]
    exact ⟨show 2^i+k+1 ≤ 3*span p by omega,by decide⟩
  have scalar (z : String) (hz : z ∈ localNames) : FitsRef D κ p env (ptr z) :=
    local_fits hz
  have fb := scalar "B" (by decide)
  have fh := scalar "H" (by decide)
  have fv := scalar "V" (by decide)
  have ft := scalar "tmp" (by decide)
  have fq := fit "Q" (by decide)
  have fy := fit "Y" (by decide)
  have fx := fit "X" (by decide)
  let bit := BitPlanes.plane D i k
  let lo := if bit = 0 then s "Q" k else s "A" k
  let up := if bit = 0 then s "Q" (2^i+k) else s "Q" k
  let a := put s "H" 0 bit
  let b := put a "V" 0 lo
  let c := put b "Y" k (if s "tmp" 0 = 0 then lo else s "Y" k)
  let d := put c "V" 0 up
  let f := put d "X" k (if s "tmp" 0 = 0 then up else s "X" k)
  have ra : Runs D κ p env (.call ⟨WideDigit,WideDigit.tm⟩ ["K",1,"I"] [ptr "B"] [ptr "H"]) s a := by
    have hd : Size.eval κ env "I" = i := by simp [env,Size.eval,bindVar,index]
    have z := Runs.bit (s := s) (i := "I") key fh fb
    rw [hd,show get s κ env (ptr "B") = ↑k from count,BitPlanes.digit (hk.trans h.space)] at z
    exact z
  have rb : Runs D κ p env (.select (ptr "V") (ptr "H") (cell "A") (cell "Q")) a b := by
    have z := Runs.sel (s := a) fv fh (fit "A" (by decide)) fq
    rw [Stripes.get,Stripes.get,Stripes.get,addr,addr] at z
    exact z
  have rc : Runs D κ p env (.select (cell "Y") (ptr "tmp") (cell "Y") (ptr "V")) b c := by
    have z := Runs.sel (s := b) fy ft fy fv
    rw [Stripes.set,Stripes.get,Stripes.get,Stripes.get,addr] at z
    exact z
  have rd : Runs D κ p env (.select (ptr "V") (ptr "H") (cell "Q") (cell "Q" "c" offset)) c d := by
    have z := Runs.sel (s := c) fv fh fq far
    rw [Stripes.get,Stripes.get,Stripes.get,addr,ahead] at z
    exact z
  have rf : Runs D κ p env (.select (cell "X") (ptr "tmp") (cell "X") (ptr "V")) d f := by
    have z := Runs.sel (s := d) fx ft fx fv
    rw [Stripes.set,Stripes.get,Stripes.get,Stripes.get,addr] at z
    exact z
  have rt : Runs D κ p env (add (ptr "B") (ptr "B") (ptr "U")) f
      (put f "B" 0 (f "B" 0 + f "U" 0)) :=
    Runs.add key fb fb (scalar "U" (by decide))
  rw [show f "B" 0 = ↑k from count,show f "U" 0 = 1 from hu,← Nat.cast_succ] at rt
  refine ⟨_,.cons ra (.cons rb (.cons rc (.cons rd (.cons rf (.cons rt .nil))))),?_,rfl,rfl,rfl⟩
  intro z hz
  simp [touched] at hz
  simp [f,d,c,b,a,put,hz]

/-- No modular alias can trigger a second write, including for excess levels. -/
private theorem zero_iff (h : Bounds D p e r R v) (hw : w ≤ R) (hj : j < R) (hi : i < R) :
    (↑(j+w : ℕ) : ZMod D.q) - ↑i = 0 ↔ j+w = i := by
  have lim : 2*R ≤ 2^R := by
    clear h hw hj hi
    cases R with
    | zero => decide
    | succ n =>
      rw [pow_succ,mul_comm 2]
      exact Nat.mul_le_mul_right 2 (Nat.lt_two_pow_self (n := n))
  have := lim.trans_lt h.space
  rw [sub_eq_zero]
  refine ⟨fun he => ?_,fun he => congrArg _ he⟩
  have hv := congrArg ZMod.val he
  rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (show j+w < D.q by omega),
    Nat.mod_eq_of_lt (show i < D.q by omega)] at hv

/-- The scratch reads outside the F-prefix are discarded by select_pair. -/
private theorem scan_run (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (index : e "I" = i) (hi : i < R) (hu : s "U" 0 = 1)
    (zero : s "B" 0 = 0) (hit : s "tmp" 0 = 0 ↔ j+w = i)
    (saved : Has (s "Q") 0 (2^R) x)
    (shift : ∀ l < 2^R, s "A" (2^i+l) = s "Q" l) :
    ∃ t, Runs D κ p e (.loop "c" "F" lane) s t ∧ Preserves s t touched ∧
      (∀ l, t "Y" l = if l < 2^R ∧ j+w = i then broadcast (2^R) w j false x l else s "Y" l) ∧
      (∀ l, t "X" l = if l < 2^R ∧ j+w = i then broadcast (2^R) w j true x l else s "X" l) := by
  let even := broadcast (2^R) w j false x
  let odd := broadcast (2^R) w j true x
  let I := fun (k : ℕ) (t : Bank D) => Preserves s t touched ∧ t "B" 0 = ↑k ∧
    (∀ l, t "Y" l = if l < k ∧ j+w = i then even l else s "Y" l) ∧
    (∀ l, t "X" l = if l < k ∧ j+w = i then odd l else s "X" l)
  have run : ∃ t, Runs D κ p e (.loop "c" "F" lane) s t ∧ I (2^R) t := by
    refine Runs.loop_inv (I := I) h.f ⟨fun _ _ => rfl,by simpa using zero,by simp,by simp⟩ ?_
    rintro k hk t ⟨fr,cnt,ty,tx⟩
    obtain ⟨u,ru,fu,cu,uy,ux⟩ := lane_run (κ := κ) h alloc index hi hk
      (by rw [fr "U" (by decide),hu]) cnt
    have pair (he : j+w = i) :
        (if BitPlanes.plane D i k = 0 then s "Q" k else s "A" k) = even k ∧
        (if BitPlanes.plane D i k = 0 then s "Q" (2^i+k) else s "Q" k) = odd k := by
      rw [← he] at hi shift ⊢
      exact MergeScan.select_pair (s := fun _ => s "Q") hi hk rfl saved rfl
        (by rintro l hl rfl; exact shift l hl)
    refine ⟨u,ru,fr.again fu,cu,?_,?_⟩
    · intro l
      rw [uy]
      by_cases hl : l = k
      · subst l
        simp only [Function.update_self,fr "tmp" (by decide),fr "Q" (by decide),
          fr "A" (by decide),hit,ty,Nat.lt_irrefl,Nat.lt_succ_self,false_and,true_and,ite_false]
        split
        · exact (pair (by assumption)).1
        · rfl
      · simp only [Function.update_of_ne hl,ty,show l < k+1 ↔ l < k by omega]
    · intro l
      rw [ux]
      by_cases hl : l = k
      · subst l
        simp only [Function.update_self,fr "tmp" (by decide),fr "Q" (by decide),
          hit,tx,Nat.lt_irrefl,Nat.lt_succ_self,false_and,true_and,ite_false]
        split
        · exact (pair (by assumption)).2
        · rfl
      · simp only [Function.update_of_ne hl,tx,show l < k+1 ↔ l < k by omega]
  obtain ⟨t,rt,ft,_,ty,tx⟩ := run
  exact ⟨t,rt,ft,ty,tx⟩

private def writes := ["X","Y","B","H","tmp","A","V"]

private theorem step_run (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (index : e "I" = i) (hi : i < R) (hu : s "U" 0 = 1)
    (hw : w ≤ R) (hj : j < R) (cnt : s "tmp" 0 = ↑(j+w : ℕ) - ↑i)
    (saved : Has (s "Q") 0 (2^R) x) :
    ∃ t, Runs D κ p e step s t ∧ Preserves s t writes ∧
      t "tmp" 0 = ↑(j+w : ℕ) - ↑(i+1 : ℕ) ∧
      (∀ l, t "Y" l = if l < 2^R ∧ j+w = i then broadcast (2^R) w j false x l else s "Y" l) ∧
      (∀ l, t "X" l = if l < 2^R ∧ j+w = i then broadcast (2^R) w j true x l else s "X" l) := by
  have off : offset.eval κ e = 2^i := by simp [offset,Size.eval,index]
  have dist : 2^i < 2^R := Nat.pow_lt_pow_right (by decide) hi
  have src : FitsRef D κ p e (ptr "Q") (2^R) :=
    ⟨show 0+2^R ≤ 3*span p by omega,Nat.two_pow_pos _⟩
  have dst : FitsRef D κ p e (ptr "A" offset) (2^R) :=
    ⟨show offset.eval κ e + 0 + 2^R ≤ 3*span p by omega,Nat.two_pow_pos _⟩
  let a := writeRange s "A" (2^i) (2^R) (s "Q")
  have ra : Runs D κ p e (.copy (ptr "A" offset) (ptr "Q") "F") s a := by
    simpa [a,ptr,Index.eval,off] using Runs.copy (s := s) (sz := "F") h.f dst src
  have fa : Preserves s a ["A"] := fun _ hn => Function.update_of_ne (by simpa using hn) _ _
  let b := put a "B" 0 0
  have un : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  have rb : Runs D κ p e (sub (ptr "B") (ptr "U") (ptr "U")) a b := by
    have z := Runs.sub (s := a) h.k (local_fits (b := "B") (by decide)) un un
    rw [sub_self] at z
    exact z
  have fb : Preserves s b ["A","B"] := fa.chain (put_frame _ _ _ _)
  have hit : b "tmp" 0 = 0 ↔ j+w = i := by
    rw [fb "tmp" (by decide),cnt]
    exact zero_iff h hw hj hi
  obtain ⟨c,rc,fc,cy,cx⟩ := scan_run (κ := κ) (s := b) h alloc index hi hu rfl hit saved
    (by intro l hl; simp [b,put,a,writeRange,hl])
  have f := fb.chain fc
  have ft : FitsRef D κ p e (ptr "tmp") := local_fits (by decide)
  have rt : Runs D κ p e (sub (ptr "tmp") (ptr "tmp") (ptr "U")) c
      (put c "tmp" 0 (c "tmp" 0 - c "U" 0)) := Runs.sub h.k ft ft un
  rw [f "tmp" (by decide),f "U" (by decide),cnt,hu,sub_sub,← Nat.cast_succ] at rt
  refine ⟨_,.cons ra (.cons rb (.cons rc (.cons rt .nil))),?_,rfl,cy,cx⟩
  exact (f.chain (put_frame _ _ _ _)).more (by simp [touched,writes])

/-- Only eight banks are touched. In particular the J marker survives. -/
def footprint := ["X","Y","B","H","Q","tmp","A","V"]

/-- A miss preserves both entire banks. A hit replaces exactly their prefixes. -/
theorem run_exact (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (mid : s "mid" 0 = ↑w) (hw : w ≤ R)
    (level : e "level" = j) (hj : j < R) (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t footprint ∧ Has (t "Q") 0 (2^R) x ∧
      (∀ l, t "Y" l = if l < 2^R ∧ j+w < R then broadcast (2^R) w j false x l else s "Y" l) ∧
      (∀ l, t "X" l = if l < 2^R ∧ j+w < R then broadcast (2^R) w j true x l else s "X" l) := by
  obtain ⟨a,ra,fa,qa⟩ := Sweep.transfer_run (κ := κ) (toBuf := "Q") (fromBuf := "X")
    h s (by decide) (by decide)
  let b := put a "tmp" 0 (↑j)
  have rb : Runs D κ p e (Sweep.constant "tmp" "level") a b :=
    Sweep.constant_run h.k (by rw [fa "U" (by decide),hu]) (by decide) (by decide) level
  have ft : FitsRef D κ p e (ptr "tmp") := local_fits (by decide)
  let c := put b "tmp" 0 (↑(j+w : ℕ))
  have rc : Runs D κ p e (add (ptr "tmp") (ptr "tmp") (ptr "mid")) b c := by
    have z : Runs D κ p e (add (ptr "tmp") (ptr "tmp") (ptr "mid")) b
        (put b "tmp" 0 (b "tmp" 0 + b "mid" 0)) :=
      Runs.add h.k ft ft (local_fits (by decide))
    rw [show b "tmp" 0 = ↑j by rfl,show b "mid" 0 = ↑w from (congrFun (fa "mid" (by decide)) 0).trans mid,
      ← Nat.cast_add] at z
    exact z
  have fc : Preserves s c ["Q","tmp"] :=
    fa.chain ((put_frame _ _ _ _).again (put_frame _ _ _ _))
  have qc : Has (c "Q") 0 (2^R) x := by
    intro l hl
    have d := input l hl
    rw [zero_add] at d
    exact (qa l hl).trans d
  let even := broadcast (2^R) w j false x
  let odd := broadcast (2^R) w j true x
  let I := fun (i : ℕ) (t : Bank D) => Preserves c t writes ∧
    t "tmp" 0 = ↑(j+w : ℕ) - ↑i ∧
    (∀ l, t "Y" l = if l < 2^R ∧ j+w < i then even l else s "Y" l) ∧
    (∀ l, t "X" l = if l < 2^R ∧ j+w < i then odd l else s "X" l)
  have init : I 0 c := by
    refine ⟨fun _ _ => rfl,?_,?_,?_⟩
    · simp [c,put]
    · simp [fc "Y" (by decide)]
    · simp [fc "X" (by decide)]
  have loop : ∃ t, Runs D κ p e (.loop "I" "lgF" step) c t ∧ I R t := by
    refine Runs.loop_inv (I := I) h.address init ?_
    rintro i hi t ⟨fr,cnt,ty,tx⟩
    obtain ⟨u,ru,fu,cu,uy,ux⟩ := step_run (κ := κ) (s := t) (x := x) (h.bind "I" i) alloc
      (by simp [bindVar]) hi (by rw [fr "U" (by decide),fc "U" (by decide),hu]) hw hj cnt
      (by rw [fr "Q" (by decide)]; exact qc)
    refine ⟨u,ru,fr.again fu,cu,?_,?_⟩
    · intro l
      rw [uy,ty]
      unfold even
      split_ifs <;> first | rfl | omega
    · intro l
      rw [ux,tx]
      unfold odd
      split_ifs <;> first | rfl | omega
  obtain ⟨t,rt,fr,_,ty,tx⟩ := loop
  refine ⟨_,.cons ra (.cons rb (.cons rc (.cons rt .nil))),?_,?_,ty,tx⟩
  · exact (fc.chain fr).more (by simp [writes,footprint])
  · rw [fr "Q" (by decide)]
    exact qc

/-- The full frame and prefix interface for the adaptive merge loop. -/
theorem pair_run (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (mid : s "mid" 0 = ↑w) (hw : w ≤ R)
    (level : e "level" = j) (hj : j < R) (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      (j+w < R → Has (t "Y") 0 (2^R) (broadcast (2^R) w j false x) ∧
        Has (t "X") 0 (2^R) (broadcast (2^R) w j true x)) := by
  obtain ⟨t,rt,fr,_,ty,tx⟩ := run_exact (κ := κ) h alloc hu mid hw level hj input
  refine ⟨t,rt,fr.more (by simp [footprint,changes]),fun hit => ⟨?_,?_⟩⟩
  · intro l hl
    rw [zero_add,ty,ite_eq_left ⟨hl,hit⟩]
  · intro l hl
    rw [zero_add,tx,ite_eq_left ⟨hl,hit⟩]

/-! ## Circuit work and memory on the FFT arena -/

namespace Cost

/-- Use the same three-span banks as Stripes, including the scalar scratch. -/
def program (S j : ℕ) : Implementation where
  name := "Floating butterfly broadcasts"
  sizes := [("K",width S),("F",Sweep.total S),("lgF",Sweep.addrBits S),
    ("choices",Sweep.bound S),("e",BitPlanes.Cost.exponent S),("level",.const j)]
  buffers := ("U" :: "mid" :: footprint).map fun b => ⟨b,.mul 3 "F","K"⟩
  algorithms := [⟨"Pair",["X","U","mid"],["X","Y"],node⟩]

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem valid (S j : ℕ) : (program S j).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

theorem ready (S j κ : ℕ) (hs : 0 < S) :
    let e := (program S j).sizeEnv κ
    Bounds (dims S κ) (Sweep.arena S κ) e (ringExp S κ) (Sweep.R S κ)
      (Sweep.splits S κ) ∧ Sweep.L S κ ≤ span (Sweep.arena S κ) ∧ e "level" = j :=
  ⟨Bounds.of_dims hs rfl rfl rfl rfl rfl,(Sweep.span_arena S κ).symm.le,rfl⟩

def scratchBits (S j κ : ℕ) :=
  let g := program S j
  ((g.buffers.filter (fun b => b.name != "U" && b.name != "mid" &&
    b.name != "X" && b.name != "Y")).map fun b =>
      b.length.eval κ (g.sizeEnv κ) * b.width.eval κ (g.sizeEnv κ)).sum

theorem scratch_exact (S j κ : ℕ) :
    scratchBits S j κ = 18 * Sweep.L S κ * (dims S κ).K := by
  let a := 3 * Sweep.L S κ * (dims S κ).K
  change a+(a+(a+(a+(a+(a+0))))) = _
  unfold a
  ring

private def moves (K : Size) : ℕ → Size
  | 0 => 1
  | n+1 => moves K n + 2*K

def init (K : Size) (j : ℕ) :=
  let ar := K+(K+K+K)
  match j with
  | 0 => ar
  | 1 => ar+(ar+1)
  | j+2 => ar+Size.const (j+2)*(ar+1)

/-- Eight unit-stride references in the inner loop. Each nonlinear
offset costs an entire three-span bank in the outer loop. -/
def expanded (F K R : Size) (j : ℕ) :=
  let ar := K+(K+K+K)
  let sel := K+K+K+K
  let digit := (K+1+(R+1*R))+(K+K)
  let scan := F*((digit+(sel+(sel+(sel+(sel+ar)))))+moves K 8)
  let full := (3*F)*K
  let sweep := R*((F*K+(ar+(scan+ar)))+(1+full+full))
  F*K+(init K j+(ar+sweep))

theorem work_expanded (S j : ℕ) :
    node.work (program S j) = expanded (Sweep.total S) (width S) (Sweep.addrBits S) j := by
  rcases j with _|_|j <;> run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

def cost (F K R j : ℕ) :=
  F*K + 8*K + j*(4*K+1) + R*(8*K+1+F*(46*K+2+2*R))

private theorem eval_expanded (F K R : Size) (j κ : ℕ) :
    (expanded F K R j).evalK κ = cost (F.evalK κ) (K.evalK κ) (R.evalK κ) j := by
  rcases j with _|_|j <;> simp only [expanded,init,moves,Size.evalK,Size.eval,cost] <;> ring

theorem exact_work (S j κ : ℕ) :
    (node.work (program S j)).evalK κ =
      cost (Sweep.L S κ) (dims S κ).K (Sweep.R S κ) j := by
  rw [work_expanded,eval_expanded]
  rfl

/-- The circuit costs at most 47 full scans per physical bit even with
the nonlinear head movement and one-time snapshot charged. -/
theorem bounds (S j κ : ℕ) (hj : j ≤ Sweep.R S κ) :
    let volume := Sweep.R S κ * (Sweep.L S κ * (dims S κ).K)
    46 * volume ≤ (node.work (program S j)).evalK κ ∧
      (node.work (program S j)).evalK κ ≤ 47 * volume := by
  let R := Sweep.R S κ
  let F := Sweep.L S κ
  let K := (dims S κ).K
  have hr : 8 ≤ R := by unfold R Sweep.R Sweep.splits; omega
  have hf : 128 ≤ F := Nat.pow_le_pow_right (show 0 < 2 by decide) (by omega : 7 ≤ R)
  have hk : 4*R + 6 + 1 < K := Sweep.signed_room S κ
  have h1 := Nat.mul_le_mul_right (F*K) hr
  have h2 := Nat.mul_le_mul_left R (Nat.mul_le_mul_left F (show 2*(2+2*R) ≤ K by omega))
  have h3 := Nat.mul_le_mul_left R (Nat.mul_le_mul_right K hf)
  change j ≤ R at hj
  have h4 := Nat.mul_le_mul_right (4*K+1) hj
  have h5 := Nat.mul_le_mul_right K hr
  have h6 := Nat.mul_le_mul_left R (show 1 ≤ K by omega)
  rw [exact_work]
  change 46*(R*(F*K)) ≤ cost F K R j ∧ cost F K R j ≤ 47*(R*(F*K))
  unfold cost
  ring_nf at h1 h2 h3 h4 h5 h6 ⊢
  omega

theorem order (S : ℕ) (levelAt : ℕ → ℕ) (hj : ∀ κ, levelAt κ ≤ Sweep.R S κ) :
    IsTheta (fun κ => (node.work (program S (levelAt κ))).evalK κ) ⟨3,4⟩ := by
  have hr : IsTheta (Sweep.addrBits S).evalK ⟨0,1⟩ := by
    unfold Sweep.addrBits Sweep.bound
    generalize addr S = a
    cases a <;> apply Size.order_sound <;> rfl
  obtain ⟨c,k,hc,hb⟩ := hr.mul (Sweep.memory_order S)
  refine ⟨c*47,k,by omega,?_⟩
  intro κ hκ
  obtain ⟨u,l⟩ := hb κ hκ
  obtain ⟨lo,up⟩ := bounds S _ κ (hj κ)
  constructor
  · apply up.trans
    rw [mul_comm c, mul_assoc]
    exact Nat.mul_le_mul_left _ u
  · apply l.trans
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    exact le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 46))
      (lo.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 47)))

end Cost
end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FloatingPair
