import PE.ExpLUT.Practical.CircuitSecretVector

open AdvancedEncryption.ExpLUT.Practical

/-! Straight-line Boolean circuits over shared wires. A context contains signals
available at zero additional cost. Only a single binary Boolean operation
may introduce a new signal. Costs count these operations, including all
intermediate results. -/
namespace ExpLUTSaved.Net
open Cslib Turing CoinLoader.Gates
noncomputable section
set_option maxHeartbeats 1000000
abbrev Sig (S : Type) := S → Bool
abbrev Ctx (S : Type) := Set (Sig S)
variable {S : Type} {G H K : Ctx S} {a b : Sig S} {u v n m : ℕ}

def Known (G : Ctx S) (a : Sig S) : Prop := a ∈ G ∨ ∃ d, a = fun _ => d
def Word (G : Ctx S) (f : S → ℕ) : Prop := ∀ i, Known G (fun t => (f t).testBit i)
def Fits (f : S → ℕ) (n : ℕ) := ∀ t, f t < 2^n

inductive Plan : Ctx S → Ctx S → ℕ → Prop
  | nil {G : Ctx S} : Plan G G 0
  | op {G : Ctx S} {a b : Sig S} (ka : Known G a) (kb : Known G b) (f : Bool → Bool → Bool) :
      Plan G (insert (fun t => f (a t) (b t)) G) 1
  | seq {G H K : Ctx S} {u v : ℕ} : Plan G H u → Plan H K v → Plan G K (u+v)
  | weaken {G H : Ctx S} {u v : ℕ} : Plan G H u → u ≤ v → Plan G H v

theorem Plan.sub (p : Plan G H u) : G ⊆ H := by
  induction p with
  | nil => exact Set.Subset.rfl
  | op => exact Set.subset_insert _ _
  | seq _ _ i j => exact i.trans j
  | weaken _ _ i => exact i

theorem Known.up (h : Known G a) (p : Plan G H u) : Known H a := h.imp_left (fun h => p.sub h)
theorem Word.up {f : S → ℕ} (h : Word G f) (p : Plan G H u) : Word H f :=
  fun i => (h i).up p
theorem kc (d : Bool) : Known G (fun _ => d) := Or.inr ⟨_,rfl⟩
theorem wc (d : ℕ) : Word G (fun _ => d) := fun _ => kc _

theorem gate (ka : Known G a) (kb : Known G b) (f : Bool → Bool → Bool) :
    ∃ H, Plan G H 1 ∧ Known H (fun t => f (a t) (b t)) :=
  ⟨_, .op ka kb f, Or.inl (Set.mem_insert _ _)⟩

variable {f g : S → ℕ}
theorem Fits.pad (h : Fits f n) (e : n ≤ m) : Fits f m :=
  fun t => (h t).trans_le (Nat.pow_le_pow_right (by decide) e)
theorem Fits.mul (hf : Fits f n) (hg : Fits g m) : Fits (fun t => f t*g t) (n+m) := by
  intro t
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (hf t) (hg t)
theorem Fits.add (hf : Fits f n) (hg : Fits g n) : Fits (fun t => f t+g t) (n+1) := by
  intro t
  rw [pow_succ]
  have := hf t
  have := hg t
  dsimp
  omega

theorem word_of_low (hf : Fits f n)
    (h : ∀ i, i < n → Known G (fun t => (f t).testBit i)) : Word G f := by
  intro i
  by_cases hi : i < n
  · exact h _ hi
  · exact Or.inr ⟨false, funext fun t => Nat.testBit_lt_two_pow (hf.pad (by omega : n ≤ i) t)⟩

theorem Word.shr (h : Word G f) (k : ℕ) : Word G (fun t => f t / 2^k) := by
  intro i
  simp only [Nat.testBit_div_two_pow]
  exact h _
theorem Word.low (h : Word G f) (k : ℕ) : Word G (fun t => f t % 2^k) := by
  intro i
  by_cases hi : i < k
  · simpa [Nat.testBit_mod_two_pow,hi] using h i
  · simp [Nat.testBit_mod_two_pow,hi]
    exact kc false
theorem Word.shl (h : Word G f) (k : ℕ) : Word G (fun t => 2^k * f t) := by
  intro i
  by_cases hi : i ≥ k
  · simpa [Nat.testBit_two_pow_mul,hi] using h (i-k)
  · simp only [Nat.testBit_two_pow_mul, decide_eq_false hi, Bool.false_and]
    exact kc false

theorem perBit {q : S → ℕ → Bool} (n d : ℕ)
    (compute : ∀ i, i < n → ∀ H, G ⊆ H → ∃ K, Plan H K d ∧ Known K (fun t => q t i)) :
    ∃ H, Plan G H (n*d) ∧ ∀ i, i < n → Known H (fun t => q t i) := by
  induction n with
  | zero => exact ⟨_, Plan.nil.weaken (by omega), by simp⟩
  | succ n ih =>
    obtain ⟨H,p,h⟩ := ih (fun i hi => compute i (by omega))
    obtain ⟨K,r,w⟩ := compute n (by omega) H p.sub
    rw [Nat.succ_mul]
    refine ⟨_,p.seq r,fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · exact e.symm ▸ w
    · exact (h i e).up r

theorem Known.inc (h : Known G a) (e : G ⊆ H) : Known H a := h.imp_left (@e _)

theorem mux (ka : Known G a) (kf : Word G f) (kg : Word G g)
    (hf : Fits f n) (hg : Fits g n) :
    ∃ H, Plan G H (n*3) ∧ Word H (fun t => if a t then f t else g t) := by
  have fits : Fits (fun t => if a t then f t else g t) n := by
    intro t
    dsimp
    split
    · exact hf t
    · exact hg t
  suffices ∃ H, Plan G H (n*3) ∧ ∀ i, i < n →
      Known H (fun t => (if a t then f t else g t).testBit i) by
    obtain ⟨H,p,h⟩ := this
    exact ⟨_,p,word_of_low fits h⟩
  refine perBit (q := fun t i => (if a t then f t else g t).testBit i) n 3 ?_
  intro i hi H e
  obtain ⟨J,p,w⟩ := gate (ka.inc e) ((kf i).inc e) (· && ·)
  obtain ⟨K,r,z⟩ := gate ((ka.inc e).up p) (((kg i).inc e).up p) (fun b d => !b && d)
  obtain ⟨L,s,l⟩ := gate (w.up r) z (· || ·)
  refine ⟨_,(p.seq r).seq s,?_⟩
  convert l using 1
  funext t
  cases a t <;> simp

private theorem carry (x y : ℕ) (c : Bool) :
    (x+y+c.toNat)/2 = x/2 + y/2 +
      ((x.testBit 0 && y.testBit 0) || ((x.testBit 0 ^^ y.testBit 0) && c)).toNat := by
  simp only [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x with hx|hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy|hy <;> cases c <;> simp [hx,hy] <;> omega

private theorem sumBit (x y : ℕ) (c : Bool) :
    (x+y+c.toNat).testBit 0 = ((x.testBit 0 ^^ y.testBit 0) ^^ c) := by
  simp only [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x with hx|hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy|hy <;> cases c <;>
    simp [hx,hy] <;> omega

theorem ripple (n : ℕ) (kf : Word G f) (kg : Word G g) (ka : Known G a) :
    ∃ H, Plan G H (n*5) ∧ ∀ i, i < n →
      Known H (fun t => (f t+g t+(a t).toNat).testBit i) := by
  induction n generalizing G f g a with
  | zero => exact ⟨_, Plan.nil.weaken (by omega), by simp⟩
  | succ n ih =>
    obtain ⟨_,p,x⟩ := gate (kf 0) (kg 0) (· ^^ ·)
    obtain ⟨_,r,y⟩ := gate x (ka.up p) (· ^^ ·)
    obtain ⟨_,s,z⟩ := gate ((kf 0).up (p.seq r)) ((kg 0).up (p.seq r)) (· && ·)
    obtain ⟨_,u,v⟩ := gate (x.up (r.seq s)) (ka.up ((p.seq r).seq s)) (· && ·)
    obtain ⟨_,w,d⟩ := gate (z.up u) v (· || ·)
    have pre := (((p.seq r).seq s).seq u).seq w
    obtain ⟨H,post,h⟩ := ih ((kf.shr 1).up pre) ((kg.shr 1).up pre) d
    refine ⟨H,(pre.seq post).weaken (by omega),?_⟩
    intro i hi
    cases i with
    | zero =>
      simp only [sumBit]
      exact y.up (((s.seq u).seq w).seq post)
    | succ i =>
      simp only [Nat.testBit_succ, carry]
      exact h i (by omega)

theorem add (kf : Word G f) (kg : Word G g) (h : Fits (fun t => f t+g t) n) :
    ∃ H, Plan G H (n*5) ∧ Word H (fun t => f t+g t) := by
  obtain ⟨H,p,w⟩ := ripple n kf kg (kc false)
  exact ⟨_,p,word_of_low h (by simpa using w)⟩

theorem mul (kf : Word G f) (kg : Word G g) (hf : Fits f n)
    (hg : Fits g m) : ∃ H, Plan G H (n*((n+m)*8)) ∧ Word H (fun t => f t*g t) := by
  induction n generalizing f with
  | zero =>
    have e : (fun t => f t*g t) = fun _ => 0 := by
      funext t
      have h := hf t
      simp only [pow_zero] at h
      rw [show f t = 0 by omega, zero_mul]
    rw [e, zero_mul]
    exact ⟨_,.nil,wc 0⟩
  | succ n ih =>
    have hd : Fits (fun t => f t/2) n := by
      intro t
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      simpa [pow_succ] using hf t
    obtain ⟨_,p,w⟩ := ih (kf.shr 1) hd
    obtain ⟨_,r,z⟩ := mux ((kf 0).up p) (kg.up p) (wc 0) hg (fun _ => by positivity)
    have e (t : S) : 2^1 * (f t / 2^1 * g t) + (if (f t).testBit 0 then g t else 0) =
        f t*g t := by
      have eq : (if (f t).testBit 0 then g t else 0) = (f t % 2)*g t := by
        rcases Nat.mod_two_eq_zero_or_one (f t) with h|h <;> simp [Nat.testBit_zero,h]
      rw [eq, ← Nat.mul_assoc, ← Nat.add_mul, pow_one, Nat.div_add_mod]
    obtain ⟨_,s,k⟩ := add ((w.shl 1).up r) z (n := n+1+m) (by
      intro t
      dsimp only
      rw [e]
      exact hf.mul hg t)
    refine ⟨_,((p.seq r).seq s).weaken (by nlinarith),?_⟩
    simpa only [e] using k

private theorem borrow (x y : ℕ) (c : Bool) :
    decide (x < y+c.toNat) = decide (x/2 < y/2 +
      ((!x.testBit 0 && y.testBit 0) || ((x.testBit 0 == y.testBit 0) && c)).toNat) := by
  simp only [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x with hx|hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy|hy <;> cases c <;>
    simp [hx,hy] <;> omega

theorem lessCarry (kf : Word G f) (kg : Word G g) (ka : Known G a) (hf : Fits f n)
    (hg : Fits g n) :
    ∃ H, Plan G H (n*4) ∧ Known H (fun t => decide (f t < g t+(a t).toNat)) := by
  induction n generalizing G a f g with
  | zero =>
    refine ⟨_, Plan.nil.weaken (by omega), ?_⟩
    convert ka using 1
    funext t
    have h := hf t
    have j := hg t
    simp only [pow_zero] at h j
    cases a t <;> simp <;> omega
  | succ n ih =>
    have shrink {x : S → ℕ} (e : Fits x (n+1)) : Fits (fun t => x t / 2^1) n := by
      intro t
      dsimp
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ] using e t
    obtain ⟨_,p,x⟩ := gate (kf 0) (kg 0) (fun a b => !a && b)
    obtain ⟨_,r,y⟩ := gate ((kf 0).up p) ((kg 0).up p) (· == ·)
    obtain ⟨_,s,z⟩ := gate y (ka.up (p.seq r)) (· && ·)
    obtain ⟨_,u,v⟩ := gate (x.up (r.seq s)) z (· || ·)
    have pre := ((p.seq r).seq s).seq u
    obtain ⟨H,post,h⟩ := ih ((kf.shr 1).up pre) ((kg.shr 1).up pre) v (shrink hf) (shrink hg)
    refine ⟨H,(pre.seq post).weaken (by omega),?_⟩
    convert h using 1
    funext t
    exact borrow _ _ _

theorem less (kf : Word G f) (kg : Word G g) (hf : Fits f n)
    (hg : Fits g n) : ∃ H, Plan G H (n*4) ∧ Known H (fun t => decide (f t < g t)) := by
  simpa using lessCarry kf kg (kc false) hf hg

abbrev Tape (m : ℕ) := {c : List Bool // c.length = m}
def src (m : ℕ) : Ctx (Tape m) :=
  {a | ∃ i : ℕ, i < m ∧ a = fun t => (t.val[i]?).getD false}

def Layout (G : Ctx S) (n : ℕ) (s : S → Store) :=
  ∀ a ∈ G, ∃ i : ℕ, i < n ∧ ∀ t, ((s t).mem i).getD false = a t

private theorem locate {s : S → Store} (h : Layout G n s) (ha : Known G a) (hn : n ≤ m) :
    ∃ i : Fin (m+1), ∃ f : Option Bool → Bool, ∀ t, f ((s t).mem i.val) = a t := by
  rcases ha with ha|⟨d,rfl⟩
  · obtain ⟨i,hi,e⟩ := h a ha
    exact ⟨⟨i,by omega⟩,fun b => b.getD false,e⟩
  · exact ⟨0,fun _ => d,fun _ => rfl⟩

private theorem lower (p : Plan G H u) {s : S → Store} (hs : Layout G n s)
    (hn : n+u ≤ m) :
    ∃ gs : List (Gate (m+1)), gs.length ≤ u*3 ∧
      Layout H (n+u) (fun t => gs.foldl (evalGate []) (s t)) ∧
      ∀ t, (gs.foldl (evalGate []) (s t)).out = (s t).out := by
  induction p generalizing s n with
  | nil => exact ⟨[],by simp,hs, fun _ => rfl⟩
  | weaken _ e ih =>
    obtain ⟨gs,l,w⟩ := ih hs (by omega)
    refine ⟨gs,by omega,?_,w.2⟩
    intro a ha
    obtain ⟨i,hi,v⟩ := w.1 a ha
    exact ⟨i,by omega,v⟩
  | @op G a b ha hb f =>
    obtain ⟨i,fi,ei⟩ := locate hs ha (by omega : n ≤ m)
    obtain ⟨j,fj,ej⟩ := locate hs hb (by omega : n ≤ m)
    let gs : List (Gate (m+1)) :=
      [⟨i, fun _ _ d => {acc := fi d}⟩, ⟨j, fun b _ d => {acc := f b (fj d)}⟩,
       ⟨⟨n,by omega⟩, fun b _ _ => {acc := b, write := some (some b)}⟩]
    refine ⟨gs, le_rfl, ?_,fun t => by simp [gs,evalGate,update]⟩
    intro d hd
    rcases Set.mem_insert_iff.mp hd with rfl|e
    · exact ⟨n,by omega,fun t => by simp [gs,evalGate,update,ei,ej]⟩
    · obtain ⟨k,hk,v⟩ := hs d e
      exact ⟨k,by omega,fun t => by
        simp [gs,evalGate,update,show (k : ℤ) ≠ n by omega,v]⟩
  | seq _ _ i j =>
    obtain ⟨gs,l,w,e⟩ := i hs (by omega)
    obtain ⟨ts,k,z,d⟩ := j w (by omega)
    refine ⟨gs++ts,by rw [List.length_append]; omega,?_,?_⟩
    · simp only [List.foldl_append, ← Nat.add_assoc]
      exact z
    · intro t
      rw [List.foldl_append]
      exact (d t).trans (e t)

private theorem emitAll {s : S → Store} (hs : Layout G m s)
    (os : List (Sig S)) (h : ∀ a ∈ os, Known G a) :
    ∃ gs : List (Gate (m+1)), gs.length = os.length ∧ ∀ t,
      (gs.foldl (evalGate []) (s t)).out = (s t).out ++ os.map (fun a => a t) := by
  induction os generalizing s with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a os ih =>
    obtain ⟨i,f,e⟩ := locate hs (h a (by simp)) le_rfl
    let g : Gate (m+1) := ⟨i, fun b _ v => {acc := b, emit := some (f v)}⟩
    obtain ⟨gs,l,w⟩ := ih (s := fun t => evalGate [] (s t) g) hs (fun d hd => h d (by simp [hd]))
    refine ⟨g::gs, by simp [l],fun t => ?_⟩
    rw [List.foldl_cons, w]
    simp [g,evalGate,update,e]

def area (m u r : ℕ) :=
  let b := (u*3+r)*(2*(m+u+1)+1)+1
  let s := 2*(m+1)+b*2
  m+(m+2+b)+6*s*3*(8+s)

theorem compile {s : Stage} (hi : s.inputBound = 0) {D : Ctx (Tape s.coinCount)}
    (p : Plan (src s.coinCount) D u)
    (os : List (Sig (Tape s.coinCount))) (h : ∀ a ∈ os, Known D a)
    (spec : ∀ t : Tape s.coinCount, os.map (fun a => a t) = s.eval [] t.val) :
    ∃ C : Circuit s, C.cells = s.coinCount + u + 1 ∧ C.gates.length ≤ u*3+os.length ∧
      (program C).compile.cost ≤ area s.coinCount u os.length := by
  let init (t : Tape s.coinCount) : Store := {mem := tapeOfList t.val}
  have h0 : Layout (src s.coinCount) s.coinCount init := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,hi,fun t => by simp [init,tapeOfList_ofNat]⟩
  obtain ⟨gs,l,w,e⟩ := lower p h0 le_rfl
  obtain ⟨ts,k,z⟩ := emitAll w os h
  let C : Circuit s :=
    {cells := s.coinCount+u+1, gates := gs++ts, computes := by
        intro x c hx hc
        have hx0 : x = [] := List.length_eq_zero_iff.mp (by omega)
        subst x
        let t : Tape s.coinCount := ⟨c,hc⟩
        change ((gs++ts).foldl (evalGate []) (init t)).out = _
        rw [List.foldl_append,z,e]
        exact spec t }
  have hlen : C.gates.length ≤ u*3+os.length := by
    change (gs++ts).length ≤ _
    rw [List.length_append,k]
    omega
  refine ⟨C,rfl,hlen,(cost_le C).trans ?_⟩
  unfold area costBound stateBound bound
  dsimp only
  gcongr

def read (i n : ℕ) (c : List Bool) := Secret.value 0 (FinitePE.slot c i n)
theorem read_succ {i n : ℕ} (c : List Bool) (h : i+n < c.length) :
    read i (n+1) c = 2*read i n c + (c[i+n]?.getD false).toNat := by
  unfold read FinitePE.slot Secret.value
  rw [List.take_add_one,List.getElem?_drop,List.getElem?_eq_getElem h,List.foldl_append]
  rfl

theorem read_lt (i n : ℕ) (c : List Bool) (h : i+n ≤ c.length) : read i n c < 2^n := by
  induction n with
  | zero => simp [read,FinitePE.slot,Secret.value]
  | succ n ih =>
    rw [read_succ c (by omega),pow_succ]
    specialize ih (by omega)
    cases c[i+n]?.getD false <;> simp <;> omega

theorem read_word (i n : ℕ) (h : i+n ≤ m) : Word (src m) (fun t => read i n t.val) := by
  induction n with
  | zero => exact wc 0
  | succ n ih =>
    intro j
    have eq (t : Tape m) := read_succ (n := n) (i := i) t.val (by rw [t.property]; omega)
    simp only [eq]
    cases j with
    | zero =>
      refine Or.inl ⟨i+n,by omega,?_⟩
      funext t
      rw [Nat.testBit_zero]
      cases t.val[i+n]?.getD false <;> simp
    | succ j =>
      have e (x : ℕ) (b : Bool) : (2*x+b.toNat)/2 = x := by cases b <;> simp; omega
      simp only [Nat.testBit_succ,e]
      exact ih (by omega) _
end
end ExpLUTSaved.Net
