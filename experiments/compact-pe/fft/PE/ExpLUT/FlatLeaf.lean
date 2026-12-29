import PE.ExpLUT.FFTScan
import PE.ExpLUT.FFTShape
import PE.ExpLUT.FlatTree

/-!
# Signed leaf products on a flat bank

Form 2^B once in B[0]. For each pair, read the digits of x + 2^B
in increasing order while doubling y. The last bit cancels the bias
by retaining the accumulator or subtracting the last doubled y.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FlatLeaf
open SigabaNeo SigabaNeo.Lattices SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid Finset

variable {D : Dims} {κ F b : ℕ} {p : Plan} {e : Env} {s : Bank D}

def prefixSum (D : Dims) (u y : ZMod D.q) (n : ℕ) : ZMod D.q :=
  ∑ i ∈ range n, (slice 1 i u.val : ZMod D.q) * (2^i * y)

def word (D : Dims) (b : ℕ) (x y : ZMod D.q) :=
  let u := x + 2^b
  prefixSum D u y (b+1) - 2^b*y

private theorem step_sum (u y : ZMod D.q) (n : ℕ) :
    prefixSum D u y (n+1) =
      if (slice 1 n u.val : ZMod D.q) = 0 then prefixSum D u y n
      else prefixSum D u y n + 2^n*y := by
  rw [prefixSum, sum_range_succ, ← prefixSum]
  have : Fact (1 < D.q) := ⟨D.one_lt_q⟩
  have h : slice 1 n u.val < 2 := slice_lt 1 n _
  rcases (show slice 1 n u.val = 0 ∨ slice 1 n u.val = 1 by omega) with h|h <;> simp [h]

theorem word_eq (hk : b+1 < D.K) {x : ZMod D.q} (hx : zabs x < 2^b)
    (y : ZMod D.q) : word D b x y = x*y := by
  let u := x + 2^b
  have hu : u.val < 2^(b+1) := by
    simpa only [u,bias,Nat.succ_sub_one,Nat.add_sub_cancel,Nat.cast_pow,Nat.cast_ofNat] using
      biased_lt (D := D) (Nat.succ_pos b) hk (x := x) hx
  have h := Wide.sum_radix_carry u.val 2 (b+1)
  rw [Nat.div_eq_of_lt hu, mul_zero, add_zero] at h
  have a : ∑ i ∈ range (b+1), (2 : ZMod D.q)^i * (slice 1 i u.val : ZMod D.q) = u := by
    simpa [slice] using congrArg (Nat.cast : ℕ → ZMod D.q) h
  have r : prefixSum D u y (b+1) = u*y := by
    conv => rhs; rw [← a, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  change prefixSum D u y (b+1) - _ = _
  rw [r]
  unfold u
  ring

theorem prepare_run (hk : e "K" = D.K) (hb : e "bits" = b) (hu : s "U" 0 = 1) :
    ∃ t, Runs D κ p e prepare s t ∧ Preserves s t ["B"] ∧ t "B" 0 = 2^b := by
  let I := fun n (v : Bank D) => Preserves s v ["B"] ∧ v "B" 0 = 2^n
  have a := Runs.copy_one (s := s) (κ := κ) (p := p) (e := e)
    (local_fits (b := "B") (by decide)) (local_fits (b := "U") (by decide))
  have init : I 0 (put s "B" 0 (s "U" 0)) := ⟨put_frame _ _ _ _, by simp [put, hu]⟩
  obtain ⟨t,r,h⟩ := Runs.loop_inv (κ := κ) (p := p) (i := "d")
      (body := add (ptr "B") (ptr "B") (ptr "B")) (I := I)
      (show Size.eval κ e "bits" = b from hb) init (by
    intro n _ v hv
    have f : FitsRef D κ p (bindVar e "d" n) (ptr "B") := local_fits (by decide)
    have k : bindVar e "d" n "K" = D.K := by simp [bindVar,hk]
    refine ⟨_,Runs.add k f f f,hv.1.again (put_frame _ _ _ _),?_⟩
    change put v "B" 0 (v "B" 0 + v "B" 0) "B" 0 = _
    simp [put,hv.2,pow_succ,mul_two])
  exact ⟨_,.cons a (.cons r .nil),h⟩

def temps := ["L","V","Dg","J","A"]

private theorem tick_run (hk : e "K" = D.K) (n : ℕ) :
    ∃ t, Runs D κ p (bindVar e "d" n) tick s t ∧
      Preserves s t ["V","Dg","J","A"] ∧ t "V" 0 = s "V" 0 + s "V" 0 ∧
      t "A" 0 = if (slice 1 n (s "L" 0).val : ZMod D.q) = 0 then s "A" 0
        else s "A" 0 + s "V" 0 := by
  have k : bindVar e "d" n "K" = D.K := by simp [bindVar,hk]
  have f (z : String) (hz : z ∈ localNames := by decide) :
      FitsRef D κ p (bindVar e "d" n) (ptr z) := local_fits hz
  refine ⟨_,.cons (.bit (i := "d") k (f "Dg") (f "L"))
    (.cons (.add k (f "J") (f "A") (f "V"))
    (.cons (.sel (f "A") (f "Dg") (f "J") (f "A"))
    (.cons (.add k (f "V") (f "V") (f "V")) .nil))),?_,?_,?_⟩
  · intro z hz
    simp at hz
    simp [Stripes.set,put,ptr,hz]
  · simp [Stripes.set,Stripes.get,put,ptr,Index.eval,Size.eval]
  · simp [Stripes.set,Stripes.get,put,ptr,Index.eval,Size.eval,bindVar]

theorem core_run {x y : Ref} (hk : e "K" = D.K) (hb : e "bits" = b)
    (hu : s "B" 0 = 2^b) (fx : FitsRef D κ p e x) (fy : FitsRef D κ p e y)
    (hy : y.buf ≠ "L") :
    ∃ t, Runs D κ p e (core x y) s t ∧ Preserves s t temps ∧
      t "A" 0 = word D b (get s κ e x) (get s κ e y) := by
  have f (z : String) (hz : z ∈ localNames := by decide) :
      FitsRef D κ p e (ptr z) := local_fits hz
  let u := get s κ e x + 2^b
  let w := get s κ e y
  let I := fun n (v : Bank D) => Preserves s v temps ∧ v "L" 0 = u ∧
    v "V" 0 = 2^n*w ∧ v "A" 0 = prefixSum D u w n
  have r₁ := Runs.add (s := s) hk (f "L") fx (f "B")
  let v := put s "L" 0 (get s κ e x + s "B" 0)
  have r₂ := Runs.copy_one (s := v) (f "V") fy
  let a := put v "V" 0 (get v κ e y)
  have r₃ := Runs.sub (s := a) hk (f "A") (f "B") (f "B")
  have init : I 0 (put a "A" 0 (a "B" 0 - a "B" 0)) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro z hz
      simp [temps] at hz
      simp [put,a,v,hz]
    all_goals simp [put,a,v,u,w,Stripes.get,hy,hu,prefixSum]
  obtain ⟨t,r,ht,hl,hv,ha⟩ := Runs.loop_inv (κ := κ) (p := p) (i := "d")
      (body := tick) (I := I) (show Size.eval κ e "bits" = b from hb) init (by
    intro n _ g hg
    obtain ⟨q,r,h,vv,aa⟩ := tick_run (κ := κ) (s := g) (p := p) hk n
    refine ⟨q,r,hg.1.again (h.more (by simp [temps])),?_,?_,?_⟩
    · rw [h "L" (by decide), hg.2.1]
    · rw [vv,hg.2.2.1,pow_succ,mul_assoc,two_mul,mul_add]
    · rw [aa,hg.2.1,hg.2.2.1,hg.2.2.2,step_sum])
  refine ⟨_,.cons r₁ (.cons r₂ (.cons r₃ (.cons r
    (.cons (.bit (i := "bits") hk (f "Dg") (f "L"))
    (.cons (.sub hk (f "J") (f "A") (f "V"))
    (.cons (.sel (f "A") (f "Dg") (f "A") (f "J")) .nil)))))),?_,?_⟩
  · intro z hz
    have eq := ht z hz
    simp [temps] at hz
    simp [Stripes.set,put,ptr,hz,eq]
  · change _ = prefixSum D u w (b+1) - 2^b*w
    rw [step_sum]
    simp [Stripes.set,Stripes.get,put,ptr,Index.eval,Size.eval,hl,hv,ha,hb]
    split <;> simp

def scalar : Node := .seq [prepare, .loop "c" "F" (.seq [
  core (cell "X") (cell "Y"), .copy (cell "Z") (ptr "A") 1])]

def scratch := "B" :: temps

theorem scalar_run (h : Sweep.Room D p e F) (hb : e "bits" = b)
    (hk : b+1 < D.K) (hu : s "U" 0 = 1) :
    ∃ t, Runs D κ p e scalar s t ∧ Preserves s t ("Z" :: scratch) ∧
      (∀ i < F, zabs (s "X" i) < 2^b → t "Z" i = s "X" i * s "Y" i) ∧
      ∀ i, F ≤ i → t "Z" i = s "Z" i := by
  obtain ⟨a, ra, fa, ba⟩ := prepare_run (κ := κ) (p := p) h.k hb hu
  let I := fun n (v : Bank D) => Preserves s v ("Z" :: scratch) ∧ v "B" 0 = 2^b ∧
    (∀ i < n, zabs (s "X" i) < 2^b → v "Z" i = s "X" i * s "Y" i) ∧
    ∀ i, n ≤ i → v "Z" i = s "Z" i
  have init : I 0 a :=
    ⟨fa.more (by simp [scratch]),ba,by simp,fun i _ => congrFun (fa "Z" (by decide)) i⟩
  obtain ⟨t,rt,fr,_,out,tail⟩ := Runs.loop_inv (κ := κ) (p := p) (i := "c")
      (body := .seq [core (cell "X") (cell "Y"), .copy (cell "Z") (ptr "A") 1])
      (I := I) (show Size.eval κ e "F" = F from h.f) init (by
    intro n hn v hv
    have hn' := h.bind "c" n
    have addr (z : String) : (cell z).idx.eval κ (bindVar e "c" n) = n := by
      simp [cell,Index.eval,Size.eval,bindVar]
    have f (z : String) (hz : z ∈ localNames := by decide) :
        FitsRef D κ p (bindVar e "c" n) (cell z) := by
      unfold FitsRef
      rw [addr]
      exact ⟨hn.trans_le (h.fits hz),by decide⟩
    obtain ⟨g,rg,fg,ag⟩ := core_run hn'.k (b := b) (by simp [bindVar,hb]) hv.2.1
      (f "X") (f "Y") (by decide)
    have rc := Runs.copy_one (s := g) (f "Z") (local_fits (b := "A") (by decide))
    rw [Stripes.set,addr] at rc
    change Runs _ _ _ _ _ g (put g "Z" n (g "A" 0)) at rc
    rw [Stripes.get,Stripes.get,addr,addr] at ag
    change g "A" 0 = word D b (v "X" n) (v "Y" n) at ag
    rw [hv.1 "X" (by decide),hv.1 "Y" (by decide)] at ag
    refine ⟨_,.cons rg (.cons rc .nil),hv.1.again
      ((fg.chain (put_frame _ _ _ _)).more (by simp [scratch,temps])),?_,?_,?_⟩
    · simp [put,fg "B" (by decide),hv.2.1]
    · intro i hi hx
      by_cases he : i = n
      · subst i
        simp [put,ag,word_eq hk hx]
      · simp [put,he,fg "Z" (by decide),hv.2.2.1 i (by omega) hx]
    · intro i hi
      simp [put,show i ≠ n by omega,fg "Z" (by decide),hv.2.2.2 i (by omega)])
  exact ⟨_,.cons ra (.cons rt .nil),fr,out,tail⟩

def rowCount (S : ℕ) : Size := .pow2 (2 * Sweep.bound S + 3)

def layout (S : ℕ) (body : Node) : Implementation where
  name := "Signed leaf products"
  sizes := [("K",width S), ("F",Sweep.total S), ("bits",Sweep.signedBits S),
    ("rows",rowCount S)]
  buffers := (["U","X","Y","Z","sum"] ++ scratch).map fun z => ⟨z,3*"F","K"⟩
  algorithms := [⟨"Leaves",["U","X","Y"],["Z"],body⟩]

set_option maxRecDepth 20000
set_option maxHeartbeats 450000

theorem scalar_valid (S : ℕ) : (layout S scalar).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

def ar (K : Size) : Size := K + (K+K+K)
def startCost (K B : Size) : Size := K + B * (ar K + 1)
def coreCost (K B : Size) : Size :=
  let op := ar K
  let sel := K+K+K+K
  let d := (K+1+(B+1*B)) + (K+K)
  let inner := B*((d+(op+(sel+op)))+1)
  op+(K+(op+(inner+(d+(op+sel)))))

private def moves (K : Size) : ℕ → Size
  | 0 => 1
  | i+1 => moves K i + 2*K

def scalarCost (K B F : Size) :=
  startCost K B + F*((coreCost K B + K) + moves K 3)

theorem scalar_expanded (S : ℕ) : scalar.work (layout S scalar) =
    scalarCost (width S) (Sweep.signedBits S) (Sweep.total S) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

/-! ## Batched negacyclic products

For each pair of columns, advance through all rows. The physical strides
of X, Y and sum are 8, 8 and 16. No input-dependent address occurs.
-/

def workBanks := "sum" :: temps

variable {m : ℕ}

structure Ready (D : Dims) (p : Plan) (e : Env) (m b : ℕ) : Prop where
  key : e "K" = D.K
  bits : e "bits" = b
  rows : e "rows" = m
  length : e "F" = m*8
  space : m*8 ≤ span p

theorem Ready.bind (h : Ready D p e m b) (v : String) (j : ℕ)
    (hv : v = "i" ∨ v = "k" ∨ v = "r" := by decide) :
    Ready D p (bindVar e v j) m b := by
  rcases hv with rfl | rfl | rfl <;>
    exact ⟨by simp [bindVar,h.key],by simp [bindVar,h.bits],by simp [bindVar,h.rows],
      by simp [bindVar,h.length],h.space⟩

def entry (D : Dims) (b : ℕ) (x y : Mem D) (i k r l : ℕ) : ZMod D.q :=
  if i+k = l then word D b (x (r*8+i)) (y (r*8+k)) else 0

def Adds (D : Dims) (κ : ℕ) (p : Plan) (e : Env) (m b : ℕ)
    (body : Node) (f : Mem D → Mem D → ℕ → ℕ → ZMod D.q) : Prop :=
  ∀ s : Bank D, s "B" 0 = 2^b →
    ∃ t, Runs D κ p e body s t ∧ Preserves s t workBanks ∧
      ∀ r < m, ∀ l < 16, t "sum" (r*16+l) =
        s "sum" (r*16+l) + f (s "X") (s "Y") r l

theorem adds_loop {name : String} {body : Node}
    {f : ℕ → Mem D → Mem D → ℕ → ℕ → ZMod D.q}
    (step : ∀ i < 8, Adds D κ p (bindVar e name i) m b body (f i)) :
    Adds D κ p e m b (.loop name 8 body)
      (fun x y r l => ∑ i ∈ range 8, f i x y r l) := by
  intro s bs
  let I := fun n (v : Bank D) => Preserves s v workBanks ∧
      ∀ r < m, ∀ l < 16, v "sum" (r*16+l) =
        s "sum" (r*16+l) + ∑ i ∈ range n, f i (s "X") (s "Y") r l
  refine Runs.loop_inv (I := I) (n := 8) rfl ⟨fun _ _ => rfl,by simp⟩ ?_
  intro i hi v hv
  obtain ⟨w,r,g,a⟩ := step i hi v (by rw [hv.1 "B" (by decide),bs])
  refine ⟨_,r,hv.1.again g,?_⟩
  intro j hj l hl
  rw [a j hj l hl, hv.2 j hj l hl, hv.1 "X" (by decide), hv.1 "Y" (by decide),
    sum_range_succ,add_assoc]

private theorem pair_run (h : Ready D p e m b) {i k : ℕ}
    (ei : e "i" = i) (ek : e "k" = k) (hi : i < 8) (hk : k < 8) :
    Adds D κ p e m b pair (fun x y => entry D b x y i k) := by
  intro s bs
  let I := fun n (v : Bank D) => Preserves s v workBanks ∧
    ∀ r < m, ∀ l < 16, v "sum" (r*16+l) = s "sum" (r*16+l) +
      if r < n then entry D b (s "X") (s "Y") i k r l else 0
  have init : I 0 s := ⟨fun _ _ => rfl,by simp⟩
  obtain ⟨t,rt,gt,at'⟩ := Runs.loop_inv (κ := κ) (p := p) (i := "r")
      (body := .seq [core (input "X" "i") (input "Y" "k"),add accum accum (ptr "A")])
      (I := I) (show Size.eval κ e "rows" = m from h.rows) init (by
    intro n hn v hv
    have g := h.bind "r" n
    let a := bindVar e "r" n
    have x : (input "X" "i").idx.eval κ a = n*8+i := by
      simp [input,Index.eval,Size.eval,a,bindVar,ei,Nat.mul_comm]
    have y : (input "Y" "k").idx.eval κ a = n*8+k := by
      simp [input,Index.eval,Size.eval,a,bindVar,ek,Nat.mul_comm]
    have z : accum.idx.eval κ a = n*16+(i+k) := by
      simp [accum,Index.eval,Size.eval,a,bindVar,ei,ek,Nat.mul_comm]
    have space := h.space
    have fx : FitsRef D κ p a (input "X" "i") := by
      unfold FitsRef
      rw [x]
      change n*8+i+1 ≤ 3*span p ∧ 0 < 1
      omega
    have fy : FitsRef D κ p a (input "Y" "k") := by
      unfold FitsRef
      rw [y]
      change n*8+k+1 ≤ 3*span p ∧ 0 < 1
      omega
    have fz : FitsRef D κ p a accum := by
      unfold FitsRef
      rw [z]
      change n*16+(i+k)+1 ≤ 3*span p ∧ 0 < 1
      omega
    obtain ⟨q,r,f,w⟩ := core_run (s := v) g.key g.bits (by rw [hv.1 "B" (by decide),bs])
      fx fy (by decide)
    change q "A" 0 = word D b (v "X" ((input "X" "i").idx.eval κ a))
      (v "Y" ((input "Y" "k").idx.eval κ a)) at w
    rw [x,y,hv.1 "X" (by decide),hv.1 "Y" (by decide)] at w
    have r' := Runs.add (s := q) g.key fz fz (local_fits (b := "A") (by decide))
    change Runs _ _ _ _ _ q (put q "sum" (accum.idx.eval κ a)
      (q "sum" (accum.idx.eval κ a) + q "A" 0)) at r'
    rw [z,w] at r'
    refine ⟨_,.cons r (.cons r' .nil),hv.1.again
      ((f.chain (put_frame _ _ _ _)).more (by simp [workBanks,temps])),?_⟩
    intro j hj l hl
    rw [put,Function.update_self,f "sum" (by decide)]
    by_cases he : j = n ∧ i+k = l
    · obtain ⟨rfl,rfl⟩ := he
      rw [Function.update_self,hv.2 j hj _ (by omega)]
      simp [entry]
    · rw [Function.update_of_ne (show j*16+l ≠ n*16+(i+k) by omega),hv.2 j hj l hl]
      by_cases ej : j = n
      · simp [entry,show i+k ≠ l by omega]
      · simp only [show j < n+1 ↔ j < n by omega])
  exact ⟨t,rt,gt,fun r hr l hl => by rw [at' r hr l hl,ite_eq_left hr]⟩

def convolution (D : Dims) (b : ℕ) (x y : Mem D) (r l : ℕ) :=
  ∑ i ∈ range 8, ∑ k ∈ range 8, entry D b x y i k r l

theorem accumulate_run (h : Ready D p e m b) :
    Adds D κ p e m b accumulate (convolution D b) := by
  apply adds_loop (f := fun i x y r l => ∑ k ∈ range 8, entry D b x y i k r l)
  intro i hi
  apply adds_loop (f := fun k x y => entry D b x y i k)
  intro k hk
  exact pair_run ((h.bind "i" i).bind "k" k) (by simp [bindVar]) (by simp [bindVar]) hi hk

private theorem clear_run (h : Ready D p e m b) :
    Runs D κ p e clear s (Sweep.writes s "sum" (2*(m*8)) (fun _ => 0)) := by
  let v := fun n => Sweep.writes s "sum" n (fun _ => 0)
  have init : v 0 = s := by simp [v,Sweep.writes]
  suffices Runs D κ p e clear (v 0) (v (2*(m*8))) by rwa [init] at this
  refine Runs.loop (v := v) (show Size.eval κ e (2*"F") = 2*(m*8) by
    simp [Size.eval,h.length]) ?_
  intro n hn
  have z : (cell "sum").idx.eval κ (bindVar e "c" n) = n := by
    simp [cell,Index.eval,Size.eval,bindVar]
  have f : FitsRef D κ p (bindVar e "c" n) (cell "sum") := by
    unfold FitsRef
    rw [z]
    change n+1 ≤ 3*span p ∧ 0 < 1
    have := h.space
    omega
  have u : FitsRef D κ p (bindVar e "c" n) (ptr "U") := local_fits (by decide)
  have r := Runs.sub (s := v n) (by simp [bindVar,h.key]) f u u
  rw [sub_self, Stripes.set,z] at r
  unfold v
  rw [← Sweep.writes_succ]
  exact r

def foldAt (D : Dims) (a : Mem D) (n : ℕ) :=
  a (n/8*16 + n%8) - a (n/8*16 + (8+n%8))

private theorem finish_run (h : Ready D p e m b) :
    Runs D κ p e finish s (Sweep.writes s "Z" (m*8) (foldAt D (s "sum"))) := by
  let v := fun n => Sweep.writes s "Z" n (foldAt D (s "sum"))
  have init : v (0*8) = s := by simp [v,Sweep.writes]
  suffices Runs D κ p e finish (v (0*8)) (v (m*8)) by rwa [init] at this
  refine Runs.loop (v := fun j => v (j*8)) (n := m) h.rows ?_
  intro j hj
  rw [Nat.succ_mul]
  have r : Runs D κ p (bindVar e "r" j)
      (.loop "k" 8 (sub (input "Z" "k") (slot 0) (slot 8)))
      (v (j*8+0)) (v (j*8+8)) := by
    refine Runs.loop (v := fun k => v (j*8+k)) (n := 8) rfl ?_
    intro k hk
    let a := bindVar (bindVar e "r" j) "k" k
    have space := h.space
    have addr (d : ℕ) : (slot d).idx.eval κ a = j*16+(d+k) := by
      simp [slot,Index.eval,Size.eval,a,bindVar]
      omega
    have z : (input "Z" "k").idx.eval κ a = j*8+k := by
      simp [input,Index.eval,Size.eval,a,bindVar,Nat.mul_comm]
    have f (d : ℕ) (hd : d ≤ 8 := by decide) : FitsRef D κ p a (slot d) := by
      unfold FitsRef
      rw [addr]
      change j*16+(d+k)+1 ≤ 3*span p ∧ 0 < 1
      omega
    have out : FitsRef D κ p a (input "Z" "k") := by
      unfold FitsRef
      rw [z]
      change j*8+k+1 ≤ 3*span p ∧ 0 < 1
      omega
    have t := Runs.sub (s := v (j*8+k)) (by simp [a,bindVar,h.key]) out (f 0) (f 8)
    rw [Stripes.set,Stripes.get,Stripes.get,z,addr,addr,Nat.zero_add] at t
    have eq : foldAt D (s "sum") (j*8+k) =
        s "sum" (j*16+k) - s "sum" (j*16+(8+k)) := by
      rw [foldAt,show (j*8+k)/8 = j by omega,show (j*8+k)%8 = k by omega]
    change Runs _ _ _ _ _ _ (v (j*8+k+1))
    unfold v
    rw [← Sweep.writes_succ,eq]
    simp only [slot,v,Sweep.writes_other _ (by decide : "sum" ≠ "Z")] at t
    exact t
  exact r

def changes := "Z" :: "B" :: workBanks

theorem runs (h : Ready D p e m b) (hu : s "U" 0 = 1) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      (∀ n < m*8, t "Z" n = foldAt D (fun i =>
        convolution D b (s "X") (s "Y") (i/16) (i%16)) n) ∧
      ∀ n, m*8 ≤ n → t "Z" n = s "Z" n := by
  obtain ⟨a,ra,fa,ba⟩ := prepare_run (κ := κ) (p := p) h.key h.bits hu
  let c := Sweep.writes a "sum" (2*(m*8)) (fun _ => 0)
  have fc : Preserves a c ["sum"] := Sweep.writes_frame _ _
  obtain ⟨g,rg,fg,ag⟩ := accumulate_run (κ := κ) h c (by rw [fc "B" (by decide),ba])
  have frame := (fa.chain fc).chain fg
  have eq (i : ℕ) (hi : i < 2*(m*8)) :
      g "sum" i = convolution D b (s "X") (s "Y") (i/16) (i%16) := by
    have r := ag (i/16) (by omega) (i%16) (by omega)
    rw [show i/16*16+i%16 = i by omega, (fa.chain fc) "X" (by decide),
      (fa.chain fc) "Y" (by decide)] at r
    rw [r,show c "sum" i = 0 from Sweep.writes_before _ hi,zero_add]
  refine ⟨_,.cons ra (.cons (clear_run h) (.cons rg (.cons (finish_run h) .nil))),
    (frame.chain (Sweep.writes_frame _ _)).more ?_,?_,?_⟩
  · simp [changes,workBanks,temps]
  · intro n hn
    rw [Sweep.writes_before _ hn,foldAt,foldAt,eq _ (by omega),eq _ (by omega)]
  · intro n hn
    simp [Sweep.writes,Nat.not_lt.mpr hn,frame "Z" (by decide)]

open FlatTree

/-- The active prefix agrees with the logical product even if unused
physical rows contain arbitrary data outside the centered bound. -/
theorem bottom_run (h : Ready D p e m b) (hu : s "U" 0 = 1)
    (hk : b+1 < D.K) {sh : Shape} (hn : sh.n = 8) (hb : sh.bits ≤ b)
    (hc : sh.cells ≤ m*8) {x y : Mem D} (hx : ShortLeft D sh x)
    (left : ∀ i < sh.cells, s "X" i = x i) (right : ∀ i < sh.cells, s "Y" i = y i) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      (∀ i < sh.cells, t "Z" i = bottom D sh.cells sh x y i) ∧
      ∀ i, m*8 ≤ i → t "Z" i = s "Z" i := by
  obtain ⟨t,rt,fr,a,tail⟩ := runs (κ := κ) (p := p) h hu
  refine ⟨t,rt,fr,?_,tail⟩
  intro i hi
  have hi' : i < sh.count*8 := by simpa [Shape.cells,hn] using hi
  have hj : i/8 < sh.count := (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).mpr hi'
  have ht : i%8 < 8 := by omega
  have eq (l : ℕ) : convolution D b (s "X") (s "Y") (i/8) l =
      ∑ a ∈ range 8, ∑ c ∈ range 8, if a+c = l then
        CoeffFFT.scalar D sh.bits (row D 8 x (i/8) a) (row D 8 y (i/8) c) else 0 := by
    refine sum_congr rfl fun a ha => sum_congr rfl fun c hc => ?_
    rw [mem_range] at ha hc
    have short := hx _ hj a (by rwa [hn])
    rw [hn,row,ite_eq_left ha] at short
    have inside (k : ℕ) (h : k < 8) : i/8*8+k < sh.cells := by
      rw [Shape.cells,hn]
      exact addr_lt hj h
    rw [entry,left _ (inside a ha),right _ (inside c hc),row,row,ite_eq_left ha,
      ite_eq_left hc,CoeffFFT.scalar_eq _ _ _ _ short,
      word_eq hk (short.trans_le (Nat.pow_le_pow_right (by decide) hb))]
  have idx : i/8*8+i%8 = i := by omega
  have pack := pack_at D (L := sh.cells)
    (fun j => CoeffFFT.leaf D 8 sh.bits (row D 8 x j) (row D 8 y j))
    (show sh.count*8 ≤ sh.cells by rw [Shape.cells,hn]) hj ht
  rw [idx] at pack
  rw [a i (hi.trans_le hc),bottom,hn,pack,CoeffFFT.leaf,CoeffFFT.tab_at _ _ ht,
    CoeffFFT.tab_at _ _ (by omega),CoeffFFT.tab_at _ _ (by omega),foldAt]
  rw [show (i/8*16+i%8)/16 = i/8 by omega,show (i/8*16+i%8)%16 = i%8 by omega,
    show (i/8*16+(8+i%8))/16 = i/8 by omega,
    show (i/8*16+(8+i%8))%16 = 8+i%8 by omega,eq,eq]

/-! ## Cost of all calls, selects, copies and head motion -/

theorem valid (S : ℕ) : (layout S node).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

def rowCost (K B F M : Size) : Size :=
  let clearCost := (2*F)*(ar K + moves K 1)
  let rowMoves := 1 + 2*(8*K) + 2*(8*K) + 2*(16*K) + 2*(16*K)
  let onePair := M*((coreCost K B + ar K) + rowMoves)
  let pairs := 8*(8*(onePair + moves K 3) + moves K 3)
  let endMoves := 1 + 2*(16*K) + 2*(16*K) + 2*(8*K)
  let foldCost := M*(8*(ar K + moves K 3) + endMoves)
  startCost K B + (clearCost + (pairs + foldCost))

theorem expanded (S : ℕ) : node.work (layout S node) =
    rowCost (width S) (Sweep.signedBits S) (Sweep.total S) (rowCount S) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem rowCount_eq (S κ : ℕ) : (rowCount S).evalK κ * 8 = Sweep.L S κ := by
  change 2^(2*Sweep.splits S κ + 3) * 2^3 = 2^(2*Sweep.splits S κ + 6)
  rw [← pow_add]

def cost (K B M : ℕ) :=
  4*K*B + 433*K + B + 72 + M*(960*K*B + 128*B^2 + 256*B + 7936*K + 153)

theorem cost_eq (K B F M : Size) (κ : ℕ) (h : M.evalK κ * 8 = F.evalK κ) :
    (rowCost K B F M).evalK κ = cost (K.evalK κ) (B.evalK κ) (M.evalK κ) := by
  simp only [rowCost,startCost,moves,ar,coreCost,Size.evalK,Size.eval,cost] at *
  rw [← h]
  ring

theorem exact_work (S κ : ℕ) :
    (node.work (layout S node)).evalK κ =
    cost (dims S κ).K (4*Sweep.R S κ+6) ((rowCount S).evalK κ) := by
  rw [expanded]
  exact cost_eq _ _ _ _ _ (rowCount_eq S κ)

theorem cost_bounds {K B M : ℕ} (hm : 1 ≤ M) (hb : 38 ≤ B) (hk : B ≤ K) :
    M*K*B ≤ cost K B M ∧ cost K B M ≤ 1600*(M*K*B) := by
  have a : B^2 ≤ K*B := by rw [sq]; exact Nat.mul_le_mul_right _ hk
  have b : 38*K ≤ K*B := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hb
  have c : 4*K*B + 433*K + B + 72 ≤ M*(4*K*B + 433*K + B + 72) :=
    Nat.le_mul_of_pos_left _ hm
  constructor
  · unfold cost
    rw [mul_assoc]
    exact le_trans (Nat.mul_le_mul_left M (by nlinarith)) (Nat.le_add_left _ _)
  · unfold cost
    refine (Nat.add_le_add_right c _).trans ?_
    rw [← mul_add, mul_assoc M, mul_left_comm 1600]
    apply Nat.mul_le_mul_left
    nlinarith

def benchmark (S : ℕ) := rowCount S * Stripes.Grid.width S * (ell + .const (addr S+1))

theorem benchmark_order (S : ℕ) : IsTheta (benchmark S).evalK ⟨3,4⟩ :=
  Size.order_sound (e := benchmark S) rfl

theorem work_bounds (S κ : ℕ) :
    (benchmark S).evalK κ ≤ (node.work (layout S node)).evalK κ ∧
    (node.work (layout S node)).evalK κ ≤ 60800*(benchmark S).evalK κ := by
  let l := Nat.clog 2 (κ+1)
  let t := l+(addr S+1)
  have hl : Nat.clog 2 (l+1) ≤ l := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  have hr : Sweep.R S κ = 2*(addr S+l+Nat.clog 2 (l+1)+1)+6 := rfl
  have hk := Sweep.signed_room S κ
  have hm : 1 ≤ (rowCount S).evalK κ := Nat.two_pow_pos _
  have hh := cost_bounds hm (B := 4*Sweep.R S κ+6) (K := (dims S κ).K)
    (by omega) (by omega)
  rw [exact_work]
  change (rowCount S).evalK κ * (dims S κ).K * t ≤ _ ∧
    _ ≤ 60800*((rowCount S).evalK κ * (dims S κ).K * t)
  constructor
  · exact le_trans (Nat.mul_le_mul_left _ (by unfold t; omega)) hh.1
  · refine hh.2.trans ?_
    rw [show 60800 = 1600*38 by decide, mul_assoc 1600, mul_left_comm 38]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by unfold t; omega))

theorem order (S : ℕ) : IsTheta (node.work (layout S node)).evalK ⟨3,4⟩ := by
  obtain ⟨C,k,hC,h⟩ := benchmark_order S
  refine ⟨60800*C,k,by positivity,fun κ hk => ?_⟩
  obtain ⟨a,b⟩ := work_bounds S κ
  rw [mul_assoc]
  exact ⟨b.trans (Nat.mul_le_mul_left _ (h κ hk).1),
    (h κ hk).2.trans (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide)) a)⟩

/-! ## Closed leaf dimensions and shortness -/

theorem ready (S κ : ℕ) :
    Ready (dims S κ) (Sweep.arena S κ) ((layout S node).sizeEnv κ)
      ((rowCount S).evalK κ) (4*Sweep.R S κ+6) := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · exact (rowCount_eq S κ).symm
  · rw [rowCount_eq,Sweep.span_arena]

theorem final_width {r b : ℕ} (hr : 3 ≤ r) : (tier r b (depth r)).n = 8 := by
  have lb (i : ℕ) : 3 ≤ (tier r b i).e := by
    induction i with
    | zero => exact hr
    | succ i ih =>
      rw [tier_step]
      change 3 ≤ CoeffFFT.nextExp _
      unfold CoeffFFT.nextExp
      omega
  have eq := le_antisymm ((stopped r b (depth r)).mpr le_rfl) (lb _)
  rw [Shape.n,eq]
  decide

theorem final_fits (S κ : ℕ) :
    let r := ringExp S κ
    (tier r 5 (depth r)).cells ≤ (rowCount S).evalK κ*8 ∧
    (tier r 5 (depth r)).bits ≤ 4*Sweep.R S κ+6 := by
  let r := ringExp S κ
  have bound : r + depth r + 3 ≤ Sweep.R S κ :=
    le_trans (Nat.add_le_add_right (Nat.add_le_add_left (depth_le r) r) 3)
      (Sweep.capacity S κ)
  constructor
  · rw [active,rowCount_eq]
    exact Nat.pow_le_pow_right (by decide) (show r + depth r ≤ Sweep.R S κ by omega)
  · exact (bits_le r 5 _ le_rfl).trans (by omega)

theorem leaves_run (S κ : ℕ) (hS : 0 < S) {s : Bank (dims S κ)}
    (hu : s "U" 0 = 1) (x y : Mem (dims S κ))
    (hx : ∀ i < 2^(ringExp S κ), zabs (x i) < 2^5) :
    let D := dims S κ
    let r := ringExp S κ
    let u := front D r 5 (depth r) x
    let v := front D r 5 (depth r) y
    (∀ i < FlatTree.width r, s "X" i = u i) →
    (∀ i < FlatTree.width r, s "Y" i = v i) →
    ∃ t, Runs D κ (Sweep.arena S κ) ((layout S node).sizeEnv κ) node s t ∧
      Preserves s t changes ∧
      (∀ i < FlatTree.width r, t "Z" i =
        Scan.leaves D (FlatTree.width r) (tier r 5 (depth r)) u v i) ∧
      ∀ i, Sweep.L S κ ≤ i → t "Z" i = s "Z" i := by
  intro D r u v xl yl
  have hr : 3 ≤ r := by
    have := addr_lb hS
    unfold r ringExp
    omega
  have cap := final_fits S κ
  have same : (tier r 5 (depth r)).cells = FlatTree.width r := active r 5 _
  have short := front_short D r 5 _ le_rfl x hx
  rw [Scan.leaves_eq D same short]
  have t := bottom_run (κ := κ) (ready S κ) hu (Sweep.signed_room S κ)
    (final_width hr) cap.2 cap.1 short (y := v)
    (by rw [same]; exact xl) (by rw [same]; exact yl)
  rw [same,rowCount_eq] at t
  exact t

/-- No clipping or zeroing is necessary between the leaf circuit and
the mathematical inverse schedule. Only complete active rows matter. -/
theorem back_of_leaves (r b : ℕ) (x y z : Mem D)
    (short : ∀ i < 2^r, zabs (x i) < 2^b)
    (hz : ∀ i < FlatTree.width r, z i =
      Scan.leaves D (FlatTree.width r) (tier r b (depth r))
        (front D r b (depth r) x) (front D r b (depth r) y) i) :
    row D (2^r) (back D r b (depth r) z) 0 = CoeffFFT.product D r b x y := by
  let sh := tier r b (depth r)
  have full : sh.cells = FlatTree.width r := active r b _
  have hs := front_short D r b _ le_rfl x short
  rw [Scan.leaves_eq D full hs] at hz
  have base := bottom_ok D full.le ((stopped r b _).mpr le_rfl)
    (front D r b (depth r) x) (front D r b (depth r) y)
  have real : Realizes D sh (front D r b (depth r) x) (front D r b (depth r) y) z := by
    intro j hj
    rw [← base j hj]
    funext i
    by_cases hi : i < sh.n
    · exact (ite_eq_left hi).trans ((hz _ ((addr_lt hj hi).trans_eq full)).trans (ite_eq_left hi).symm)
    · simp [row,hi]
  have root := back_ok D r b _ le_rfl x y z real 0 (show 0 < 1 by decide)
  change row D (2^r) (back D r b (depth r) z) 0 =
    CoeffFFT.product D r b (row D (2^r) x 0) (row D (2^r) y 0) at root
  rwa [root_row D _ x,root_row D _ y,clip_product] at root

theorem column (S κ : ℕ) (hS : 0 < S) {s : Bank (dims S κ)}
    (hu : s "U" 0 = 1) (x y : Rg (dims S κ)) (hx : cnorm x ≤ 16) :
    let D := dims S κ
    let h := depth D.e
    (∀ i < FlatTree.width D.e, s "X" i = front D D.e 5 h (Schoolbook.coeff x) i) →
    (∀ i < FlatTree.width D.e, s "Y" i = front D D.e 5 h (Schoolbook.coeff y) i) →
    ∃ t, Runs D κ (Sweep.arena S κ) ((layout S node).sizeEnv κ) node s t ∧
      Preserves s t changes ∧
      embed D.N D.N (row D D.N (back D D.e 5 h (t "Z")) 0) = x*y := by
  intro D h xl yl
  have short (i : ℕ) (hi : i < D.N) : zabs (Schoolbook.coeff x i) < 2^5 := by
    rw [Schoolbook.coeff,dite_eq_left hi]
    exact ((zabs_coeffs_le_cnorm _ _).trans hx).trans_lt (by decide)
  obtain ⟨t,rt,ft,out,_⟩ :=
    leaves_run S κ hS hu (Schoolbook.coeff x) (Schoolbook.coeff y) short xl yl
  refine ⟨_,rt,ft,?_⟩
  have eq := back_of_leaves (D := D) D.e 5 (Schoolbook.coeff x) (Schoolbook.coeff y)
    (t "Z") short out
  exact (congrArg (embed D.N D.N) eq).trans (CoeffFFT.column D x y hx)

/-- Exact standalone scalar scan cost, including the shared bias. -/
theorem scalar_exact_work (S κ : ℕ) :
    let K := (dims S κ).K
    let B := 4*Sweep.R S κ+6
    (scalar.work (layout S scalar)).evalK κ =
      K+B*(4*K+1)+Sweep.L S κ*(15*K*B+2*B^2+4*B+27*K+2) := by
  rw [scalar_expanded]
  suffices ∀ K B F : Size, (scalarCost K B F).evalK κ =
      K.evalK κ+B.evalK κ*(4*K.evalK κ+1)+F.evalK κ*(15*K.evalK κ*B.evalK κ+
      2*(B.evalK κ)^2+4*B.evalK κ+27*K.evalK κ+2) from
    this (Stripes.Grid.width S) (Sweep.signedBits S) (Sweep.total S)
  intro K B F
  simp only [scalarCost,coreCost,startCost,moves,ar,Size.evalK,Size.eval]
  ring

/-- Physical work includes scanning the inactive suffix of the arena. -/
theorem physical_work (S κ : ℕ) :
    let K := (dims S κ).K
    let B := 4*Sweep.R S κ+6
    let F := Sweep.L S κ
    120*(F*K*B) ≤ (node.work (layout S node)).evalK κ ∧
    (node.work (layout S node)).evalK κ ≤ 200*(F*K*B) ∧
    (scalar.work (layout S scalar)).evalK κ ≤ 64*(F*K*B) := by
  intro K B F
  let M := (rowCount S).evalK κ
  have hm : 1 ≤ M := Nat.two_pow_pos _
  have hf : M*8 = F := rowCount_eq S κ
  have hb : 38 ≤ B := by unfold B Sweep.R Sweep.splits; omega
  have hk : B ≤ K := by
    have h : B+1 < K := Sweep.signed_room S κ
    omega
  rw [exact_work,scalar_exact_work]
  constructor
  · change 120*(F*K*B) ≤ cost K B M
    unfold cost
    rw [← hf,show 120*(M*8*K*B) = M*(960*K*B) by ring]
    exact le_trans (Nat.mul_le_mul_left M (by omega)) (Nat.le_add_left _ _)
  constructor
  · rw [← hf,show 200*(M*8*K*B) = 1600*(M*K*B) by ring]
    exact (cost_bounds hm hb hk).2
  · have init : K+B*(4*K+1) ≤ F*(K+B*(4*K+1)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    change K+B*(4*K+1)+F*(15*K*B+2*B^2+4*B+27*K+2) ≤ 64*(F*K*B)
    refine (Nat.add_le_add_right init _).trans ?_
    rw [← mul_add,mul_assoc F,mul_left_comm 64]
    apply Nat.mul_le_mul_left
    have : B^2 ≤ K*B := by rw [sq]; exact Nat.mul_le_mul_right _ hk
    nlinarith

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FlatLeaf
