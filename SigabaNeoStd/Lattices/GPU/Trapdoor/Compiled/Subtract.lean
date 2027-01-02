import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRow
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SubtractPower
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TowerFields

/-! # In-place gadget subtraction after the public matrix product -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Subtract

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Rows (x)

set_option exponentiation.threshold 1536
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def descriptor (s : Shape) (dst a : ℕ) (m : Modulus) : Launch KeyOp :=
  Launch.grid1 .subtract (Launch.blocks s.cells) [s.packed,s.tower a m,dst]

abbrev call (s : Shape) (dst a : ℕ) (m : Modulus) (heap : List Alloc) :=
  (descriptor s dst a m).native heap

abbrev prog (s : Shape) (dst a : ℕ) (m : Modulus) (heap : List Alloc) :
    Machine (Cell.Threads s) := (call s dst a m heap).prog subtract_kernel

variable {s : Shape} {dst a b : ℕ} {m : Modulus} {heap : List Alloc} {R W : Loc → Prop}

private theorem arguments (h : s.Valid) (valid : m.Valid s.n)
    (k : s.length m ≤ s.digits) (ha : a < s.count) (hd : dst < 2^64) (u : Cell.Threads s) :
    let P := prog s dst a m heap
    let e := P.env u
    VectorAt e Word.Param P.init (.sp .param) 8 524288 [m.p,m.psi] ∧
    VectorAt e Word.Param P.init (.sp .param) 8 524304 [m.inv s.n,m.mu%2^64] ∧
    VectorAt e Word.Param P.init (.sp .param) 4 524328 [a,s.length m] ∧
    Load e Word.Param P.init (.sp .param) 8 786432 dst ∧
    Load e Word.Param P.init (.sp .param) 8 524320 (m.mu/2^64) ∧
    Load e Word.Param P.init (.sp .param) 4 262160 s.width ∧
    Load e Word.Param P.init (.sp .param) 4 262148 s.n ∧
    Load e Word.Param P.init (.sp .param) 4 262156 s.digits ∧
    VectorAt e Word.Param P.init (.sp .param) 4 262144 [s.base,s.n] ∧
    VectorAt e Word.Param P.init (.sp .param) 4 262152 [s.count,s.digits] ∧
    Load e Word.Param P.init (.sp .param) 4 262152 s.count := by
  have addr : ((prog s dst a m heap).env u).locate (.sp .param) =
      (subtract_kernel.vars 0).locate u.1 u.2 .param := rfl
  have hw : s.width < 2^32 := by have := h.width_le; omega
  have hn : s.n < 2^32 := by have := h.n_le; omega
  have hc : s.count < 2^32 := by have := h.towers; omega
  have hg : s.digits < 2^32 := by have := h.digits; omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Word.pair (name:=subtract_kernel.params[1].name) (o:=0) (q:=s.tower a m)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (TowerFields.prime a valid) (TowerFields.psi a valid)
  · exact Word.pair (name:=subtract_kernel.params[1].name) (o:=16) (q:=s.tower a m)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (TowerFields.inv s a m valid) (TowerFields.mu_low s a m)
  · exact Word.pair (name:=subtract_kernel.params[1].name) (o:=40) (q:=s.tower a m)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (TowerFields.index h ha m) (TowerFields.length h ha k)
  · exact Word.param (name:=subtract_kernel.params[2].name) (o:=0) (q:=dst)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (by simpa using Nat.mod_eq_of_lt hd)
  · exact Word.param (name:=subtract_kernel.params[1].name) (o:=32) (q:=s.tower a m)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (TowerFields.mu_high s a m)
  · exact Word.param (name:=subtract_kernel.params[0].name) (o:=16) (q:=s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 s.fields 4).trans (Nat.mod_eq_of_lt hw))
  · exact Word.param (name:=subtract_kernel.params[0].name) (o:=4) (q:=s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 s.fields 1).trans (Nat.mod_eq_of_lt hn))
  · exact Word.param (name:=subtract_kernel.params[0].name) (o:=12) (q:=s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 s.fields 3).trans (Nat.mod_eq_of_lt hg))
  · exact Word.pair (name:=subtract_kernel.params[0].name) (o:=0) (q:=s.packed)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 s.fields 0).trans (Nat.mod_eq_of_lt h.base.2)) ((pack_get 32 s.fields 1).trans (Nat.mod_eq_of_lt hn))
  · exact Word.pair (name:=subtract_kernel.params[0].name) (o:=8) (q:=s.packed)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 s.fields 2).trans (Nat.mod_eq_of_lt hc)) ((pack_get 32 s.fields 3).trans (Nat.mod_eq_of_lt hg))
  · exact Word.param (name:=subtract_kernel.params[0].name) (o:=8) (q:=s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 s.fields 2).trans (Nat.mod_eq_of_lt hc))

private theorem skip (h : s.Valid) (valid : m.Valid s.n) (k : s.length m ≤ s.digits)
    (ha : a < s.count) (hd : dst < 2^64) (u : Cell.Threads s)
    (allow : ∀ l, Word.Param l → R l) (out : s.cells ≤ x u) :
    let P := prog s dst a m heap
    Retired P u R W P.init (P.env u).start P.init := by
  obtain ⟨mod,mu,tag,ptr,hi,w,n,_⟩ := arguments (heap:=heap) h valid k ha hd u
  have g := (Cell.guard_eq h u).trans (decide_eq_true out)
  refine retire (C:=subtract_kernel.body)
    (path:=.block 18 [.vector [m.p,m.psi],.vector [m.inv s.n,m.mu%2^64],.vector [a,s.length m],.load dst,.load (m.mu/2^64),
        .load s.width,.load s.n] (.branch true .exit))
    (Live.refl rfl) rfl ?_
  exact path%[1,rfl,Word.vector_param mod allow [],rfl,Word.vector_param mu allow [],
      rfl,Word.vector_param tag allow [],Word.load_param ptr allow [],Word.load_param hi allow [],
      7,Word.load_param w allow [],Word.load_param n allow [],3,congrArg some g,rfl,rfl,rfl]

private def start (s : Shape) (m : Modulus) (a dst i : ℕ) :=
  point 19 [(17,i),(21,s.n),(4,m.p),(7,m.mu%2^64),(8,a),(10,dst),(11,m.mu/2^64),(18,262160)]

private theorem front (h : s.Valid) (valid : m.Valid s.n) (k : s.length m ≤ s.digits)
    (ha : a < s.count) (hd : dst < 2^64) (u : Cell.Threads s)
    (allow : ∀ l, Word.Param l → R l) (inside : x u < s.cells) :
    let P := prog s dst a m heap
    Through P u R W P.init (P.env u).start P.init (start s m a dst (x u)) := by
  obtain ⟨mod,mu,tag,ptr,hi,w,n,_⟩ := arguments (heap:=heap) h valid k ha hd u
  have g := (Cell.guard_eq h u).trans (decide_eq_false (not_le.mpr inside))
  have cvt := extend_eq (x:=s.n) (by have := h.n_le; omega)
  refine through (C:=subtract_kernel.body)
    (path:=.block 18 [.vector [m.p,m.psi],.vector [m.inv s.n,m.mu%2^64],.vector [a,s.length m],.load dst,.load (m.mu/2^64),
        .load s.width,.load s.n] (.branch false .stop)) rfl ?_
  exact path%[1,rfl,Word.vector_param mod allow [],rfl,Word.vector_param mu allow [],
      rfl,Word.vector_param tag allow [],Word.load_param ptr allow [],Word.load_param hi allow [],
      7,Word.load_param w allow [],Word.load_param n allow [],3,congrArg some g,rfl,rfl,
    congrArg some (Cell.lane_eq h u),congrArg some cvt,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

private def divided (s : Shape) (m : Modulus) (a dst i : ℕ) :=
  point 28 [(26,i/s.n),(25,short i),(17,i),(4,m.p),(7,m.mu%2^64),(8,a),(10,dst),
    (11,m.mu/2^64),(18,262160)]

section
variable {T : Type} {P : Machine T} {t : T} {i : ℕ}
  (code : (P.env t).code = subtract_kernel.body)

include code

private theorem divide (h : s.Valid) (hx : i < 2^64) :
    Through P t R W P.init (start s m a dst i) P.init (divided s m a dst i) := by
  have hn : s.n < 2^32 := by have := h.n_le; omega
  by_cases lt : i < 2^32
  · have g := (highWord_test hx).trans (decide_eq_true lt)
    refine through (path:=.block 2 [] (.branch true (.block 4 [] .stop))) code ?_
    exact path%[2,congrArg some g,2,exact_div32 _ h.n_pos hn,1,rfl,rfl,
      congrArg some (div32_eq lt hn),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
  · have g := (highWord_test hx).trans (decide_eq_false lt)
    have hn' : s.n < 2^64 := by omega
    refine through (path:=.block 2 [] (.branch false (.block 1 [] (.branch true .stop)))) code ?_
    exact path%[2,congrArg some g,exact_div 64 _ h.n_pos hn',rfl,rfl,rfl,
      congrArg some (quot_eq hx hn'),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

private def selected (s : Shape) (m : Modulus) (dst i : ℕ) :=
  point 34 [(31,i/s.n),(26,i/s.n),(25,short i),(17,i),(4,m.p),(7,m.mu%2^64),(10,dst),
    (11,m.mu/2^64),(18,262160)]

private def reduced (s : Shape) (m : Modulus) (dst i : ℕ) :=
  point 47 [(39,s.base%m.p),(31,i/s.n),(26,i/s.n),(25,short i),(17,i),(4,m.p),
    (7,m.mu%2^64),(10,dst),(11,m.mu/2^64),(18,262160)]

private theorem reduceBase (h : s.Valid) (valid : m.Valid s.n)
    (read : VectorAt (P.env t) R P.init (.sp .param) 4 262144 [s.base,s.n]) :
    Through P t R W P.init (selected s m dst i) P.init (reduced s m dst i) := by
  have hp : 0 < m.p := by have := valid.1; omega
  have cvt := extend_eq h.base.2
  have hb : extend s.base < 2^32 := cvt.symm ▸ h.base.2
  by_cases lt : m.p < 2^32
  · have g := (highWord_test valid.2.1).trans (decide_eq_true lt)
    have eq := (rem32_eq hb lt).trans (congrArg (· % m.p) cvt)
    refine through (path:=.block 4 [.vector [s.base,s.n]] (.branch true (.block 4 [] .stop))) code ?_
    exact path%[rfl,read,3,congrArg some g,2,exact_rem32 _ hp lt,1,rfl,rfl,
      congrArg some eq,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
  · have g := (highWord_test valid.2.1).trans (decide_eq_false lt)
    have eq := (remU_eq (show extend s.base < 2^64 by omega) valid.2.1).trans (congrArg (· % m.p) cvt)
    refine through (path:=.block 4 [.vector [s.base,s.n]]
      (.branch false (.block 1 [] (.branch true .stop)))) code ?_
    exact path%[rfl,read,3,congrArg some g,exact_rem 64 _ hp valid.2.1,rfl,rfl,rfl,
      congrArg some eq,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

private theorem raiseBase (h : s.Valid) (valid : m.Valid s.n) (hi : i < s.cells)
    (read : VectorAt (P.env t) R P.init (.sp .param) 4 262152 [s.count,s.digits]) :
    Through P t R W P.init (reduced s m dst i) P.init
      (Exponent.out m.p dst i (short i) (i/s.n) ((s.base%m.p)^(i/s.n%s.digits)%m.p)) := by
  have hp : 1 < m.p := by have := valid.1; omega
  have hd : s.digits < 2^32 := by have := h.digits; omega
  have d := remU_eq (Cell.column_fits h hi) hd
  have e : i/s.n%s.digits < 2^32 := (Nat.mod_lt _ h.digits.1).trans hd
  have z := (congrArg isZero32 d).trans (isZero32_eq e)
  by_cases zero : i/s.n%s.digits = 0
  · rw [zero,pow_zero,Nat.mod_eq_of_lt hp]
    have g := z.trans (decide_eq_true zero)
    refine through (path:=.block 4 [.vector [s.count,s.digits]] (.branch true .stop)) code ?_
    exact path%[rfl,read,1,exact_rem 32 _ h.digits.1 hd,1,congrArg some g,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
  · have g := z.trans (decide_eq_false zero)
    have cvt := (congrArg extend d).trans (extend_eq e)
    have step : Through P t R W P.init (reduced s m dst i) P.init
        (Exponent.top (DoubleWord.limbs m.mu) m.p dst i (short i) (i/s.n)
          (i/s.n%s.digits) (s.base%m.p) 1) := by
      refine through (path:=.block 4 [.vector [s.count,s.digits]]
        (.branch false (.block 2 [] .stop))) code ?_
      exact path%[rfl,read,1,exact_rem 32 _ h.digits.1 hd,1,congrArg some g,2,rfl,rfl,
        congrArg some cvt,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
    exact step.chain (Exponent.run _ _ _ _ _ code hp valid.2.1 (Nat.pos_of_ne_zero zero)
      (show i/s.n%s.digits < 2^64 by omega) (Nat.mod_lt _ (by omega)))

private theorem choose (h : s.Valid) (valid : m.Valid s.n) (hi : i < s.cells) (ha : a < s.count)
    (d : Load (P.env t) R P.init (.sp .param) 4 262156 s.digits)
    (b : VectorAt (P.env t) R P.init (.sp .param) 4 262144 [s.base,s.n])
    (c : VectorAt (P.env t) R P.init (.sp .param) 4 262152 [s.count,s.digits]) :
    Through P t R W P.init (divided s m a dst i) P.init
      (Exponent.out m.p dst i (short i) (i/s.n) (column s m a (i/s.n))) := by
  have hd : s.digits < 2^32 := by have := h.digits; omega
  have hj := Cell.column_fits h hi
  have e := narrow_eq hj
  have div : quot 32 (narrow (i/s.n)) s.digits = i/s.n/s.digits := by
    rw [e,quot_eq hj hd]
  have fit := (Nat.div_le_self _ s.digits).trans_lt hj
  have test := (congrArg (eq32 · a) div).trans (eq32_iff fit (by have := h.towers; omega))
  unfold column
  by_cases active : i/s.n/s.digits = a
  · rw [ite_eq_left active]
    have g := test.trans (decide_eq_true active)
    have enter : Through P t R W P.init (divided s m a dst i) P.init (selected s m dst i) := by
      refine through (path:=.block 4 [.load s.digits] (.branch true .stop)) code ?_
      exact path%[d,1,exact_div 32 _ h.digits.1 hd,1,congrArg some g,rfl,rfl,
        congrArg some e,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
    exact (enter.chain (reduceBase code h valid b)).chain (raiseBase code h valid hi c)
  · rw [ite_eq_right active]
    have g := test.trans (decide_eq_false active)
    refine through (path:=.block 4 [.load s.digits] (.branch false
      (.branch true (.block 1 [] (.branch true .stop))))) code ?_
    exact path%[d,1,exact_div 32 _ h.digits.1 hd,1,congrArg some g,rfl,1,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
end

private def writeAt (s : Shape) (m : Modulus) (dst i g : ℕ) :=
  point 226 [(40,g),(4,m.p),(10,dst),(176,((AluOp.apply (.and 64) [i/s.n,4294967295])*s.count)%2^64),
    (177,s.n),(178,i%s.n)]

private theorem offset {T : Type} {P : Machine T} {t : T} {i g : ℕ}
    (code : (P.env t).code = subtract_kernel.body) (h : s.Valid) (hx : i < 2^64)
    (c : Load (P.env t) R P.init (.sp .param) 4 262152 s.count)
    (n : Load (P.env t) R P.init (.sp .param) 4 262148 s.n) :
    Through P t R W P.init (Exponent.out m.p dst i (short i) (i/s.n) g) P.init
      (writeAt s m dst i g) := by
  have hn : s.n < 2^32 := by have := h.n_le; omega
  by_cases lt : i < 2^32
  · have test := (highWord_test hx).trans (decide_eq_true lt)
    refine through (path:=.block 4 [.load s.count,.load s.n] (.branch true (.block 4 [] .stop))) code ?_
    exact path%[c,2,n,congrArg some test,2,exact_rem32 _ h.n_pos hn,1,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,congrArg some (rem32_eq lt hn),True.intro]
  · have test := (highWord_test hx).trans (decide_eq_false lt)
    have hn' : s.n < 2^64 := by omega
    refine through (path:=.block 4 [.load s.count,.load s.n] (.branch false
      (.block 1 [] (.branch true .stop)))) code ?_
    exact path%[c,2,n,congrArg some test,exact_rem 64 _ h.n_pos hn',rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,congrArg some (remU_eq hx hn'),True.intro]

def span (s : Shape) := ((s.width-1)*s.count+1)*s.n

theorem slot_lt {i : ℕ} (h : s.Valid) (hi : i < s.cells) : slot s i < span s := by
  have c := Cell.column_lt h hi
  have he := Nat.mul_le_mul_right s.count (show i/s.n ≤ s.width-1 by omega)
  have ha := Coordinates.bound (Nat.mod_lt i h.n_pos) (Nat.lt_succ_of_le he)
  rw [Nat.mul_comm s.n,Nat.mul_comm s.n] at ha
  exact ha

variable {f : ℕ → ℕ}

private theorem active (h : s.Valid) (valid : m.Valid s.n) (k : s.length m ≤ s.digits)
    (ha : a < s.count) (u : Cell.Threads s) (allow : ∀ l, Word.Param l → R l)
    (hi : x u < s.cells) (placed : Placed heap)
    (adm : (call s dst a m heap).Admits subtract_kernel)
    (row : Region heap 6 b 8 (span s) dst)
    (before : Word.At (prog s dst a m heap).init 6 (b+8*slot s (x u)) 8 (f (x u)))
    (lim : f (x u) < m.p)
    (canRead : ∀ l, bytes 6 (b+8*slot s (x u)) 8 l → R l)
    (canWrite : ∀ l, bytes 6 (b+8*slot s (x u)) 8 l → W l) :
    let P := prog s dst a m heap
    Retired P u R W P.init (P.env u).start (Word.patch P.init (edits s m a b f (x u))) := by
  let P := prog s dst a m heap
  let i := x u
  have hx := Cell.lane_lt h u
  have lt := row.lt placed (by decide) (slot_lt h hi)
  have hd : dst < 2^64 := by omega
  obtain ⟨_,_,_,_,_,_,n,d,base,sh,c⟩ := arguments (heap:=heap) h valid k ha hd u
  have a₁ := front (heap:=heap) (W:=W) h valid k ha hd u allow hi
  have a₂ := a₁.chain (divide rfl h hx)
  have a₃ := a₂.chain (choose rfl h valid hi ha (Word.load_param d allow [])
    (Word.vector_param base allow []) (Word.vector_param sh allow []))
  have a₄ := a₃.chain (offset (m:=m) rfl h hx (Word.load_param c allow []) (Word.load_param n allow []))
  have ord : Ordinary subtract_kernel := ⟨fun _ => rfl,rfl,rfl⟩
  have loc := row.locate adm ord u.1 u.2 (by decide) (slot_lt h hi)
  have read := before.load loc canRead
  let after := (edit s m a b f i).apply P.init
  have put : Written W P.init after (Store (P.env u) after (.sp .global) 8 (dst+8*slot s (x u))
      (value s m a (x u) (f (x u)))) := Word.store _ _ loc canWrite
  rw [← addr_eq h hi lt] at read put
  rw [value,← subCode_eq valid.2.1 (column_lt valid _ _) lim] at put
  refine a₄.retire (C:=subtract_kernel.body)
    (path:=.block 11 [.load (f i),.store after] .exit) (Live.refl rfl) rfl ?_
  exact path%[5,read,4,put,rfl,rfl,rfl]

def result (s : Shape) (dst a b : ℕ) (m : Modulus) (heap : List Alloc) (f : ℕ → ℕ) :=
  Word.scatter (prog s dst a m heap).init s.cells (edits s m a b f)

theorem run (h : s.Valid) (valid : m.Valid s.n) (k : s.length m ≤ s.digits)
    (ha : a < s.count) (placed : Placed heap) (adm : (call s dst a m heap).Admits subtract_kernel)
    (row : Region heap 6 b 8 (span s) dst) (f : ℕ → ℕ)
    (before : ∀ i < s.cells, Word.At (prog s dst a m heap).init 6 (b+8*slot s i) 8 (f i))
    (lim : ∀ i < s.cells, f i < m.p) :
    let P := prog s dst a m heap
    Total P 1 (fun z => Ended P z ∧ z.mem = result s dst a b m heap f) (initial P) := by
  refine Word.scatter_grid (idx:=Rows.x) (C:=subtract_kernel.body) (extra:=fun _ => Word.Param)
    (fun _ => rfl) (by decide) ?_ (fun _ hi => Cell.cover h hi)
    Cell.unique (fun _ _ _ _ => separate h) ?_ ?_ ?_
  · intro i _ e he
    rw [List.mem_singleton.mp he]
    rfl
  · rintro i _ t l ⟨e,_,j,hj,rfl⟩ ⟨_,_,eq⟩
    contradiction
  · intro t hi
    have own : ∀ l, bytes 6 (b+8*slot s (x t)) 8 l →
        Word.ownsList Rows.x s.cells (edits s m a b f) t l :=
      fun _ hl => ⟨hi,edit s m a b f (x t),List.mem_singleton_self _,hl⟩
    exact active h valid k ha t (fun _ hl => .inl hl) hi placed adm row
      (before _ hi) (lim _ hi) (fun _ hl => .inr (own _ hl)) own
  · intro t out
    have hd := row.lt placed (by decide) (slot_lt h h.cells_range.1)
    exact skip h valid k ha (by omega) t (fun _ hl => .inl hl) out

theorem after {i : ℕ} (h : s.Valid) (valid : m.Valid s.n) (hi : i < s.cells)
    (lim : f i < m.p) :
    Word.At (result s dst a b m heap f) 6 (b+8*slot s i) 8 (value s m a i (f i)) := by
  refine Word.scatter_at (e:=edit s m a b f i) hi (List.mem_singleton_self _)
    ((difference_lt (column_lt valid _ _) lim).trans valid.2.1) ?_
  intro j _ u hu l hl hu'
  have eq : i = j := separate h l ⟨edit s m a b f i,List.mem_singleton_self _,hl⟩ ⟨u,hu,hu'⟩
  subst j
  exact ⟨rfl,(List.mem_singleton.mp hu).symm⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Subtract
