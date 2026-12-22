import PE.ExpLUT.Practical.CircuitKeyComplete

/-! Executable gate assembly. Each live signal carries its concrete
address or literal. Contexts track semantic invariants in erased predicates.
The compiler stores two sources, four truth bits and one destination per step. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace Net
abbrev Sig (S : Type) := S → Bool
variable {S : Type} {a b : Sig S} {u v n m : ℕ}

structure Ctx (S : Type) where
  len : ℕ
  has : ℕ → Sig S → Prop
  signal : ℕ → Sig S
  agrees : ∀ i a, has i a → signal i = a

variable {G H K : Ctx S}
structure Sub (G H : Ctx S) : Prop where
  len : G.len ≤ H.len
  incl : ∀ i a, i < G.len → G.has i a → H.has i a
infix:50 " ≼ₛ " => Sub
theorem Sub.refl (G : Ctx S) : G ≼ₛ G := ⟨le_rfl,fun _ _ _ h => h⟩
theorem Sub.trans (h : G ≼ₛ H) (k : H ≼ₛ K) : G ≼ₛ K :=
  ⟨h.len.trans k.len,fun i a l x => k.incl i a (l.trans_le h.len) (h.incl i a l x)⟩

inductive Src where
  | cell (i : ℕ)
  | lit (b : Bool)
deriving Repr, DecidableEq

def Src.decode (r : ℕ) : Src → Recipe.Source r
  | .cell i => ⟨⟨min i r, Nat.lt_succ_of_le (min_le_right _ _)⟩,none⟩
  | .lit b => ⟨0,some b⟩

structure Instr where
  left : Src
  right : Src
  table : Recipe.Table
  dst : ℕ

def Instr.decode (r : ℕ) (i : Instr) : Recipe.Step r :=
  ⟨i.left.decode r,i.right.decode r,i.table,⟨min i.dst r,Nat.lt_succ_of_le (min_le_right _ _)⟩⟩

def Present (G : Ctx S) (a : Sig S) : Src → Prop
  | .cell i => i < G.len ∧ G.has i a
  | .lit b => a = fun _ => b

structure Wire (P : Src → Prop) where
  src : Src
  ok : P src

def Known (G : Ctx S) (a : Sig S) := Wire (Present G a)

def Word (G : Ctx S) (f : S → ℕ) := ∀ i, Known G (fun t => (f t).testBit i)
abbrev Fits := @ExpLUTSaved.Net.Fits S

def Layout (G : Ctx S) (s : S → Store) := ∀ i a, G.has i a → i < G.len →
  ∀ t, ((s t).mem i).getD false = a t

theorem Known.read (w : Known G a) {s : S → Store} (l : Layout G s) (e : G.len ≤ m) (t : S) :
    (w.src.decode m).read ((s t).mem (w.src.decode m).addr.val) = a t := by
  rcases w with ⟨(i|d),h⟩
  · change i < G.len ∧ _ at h
    simp only [Src.decode,Recipe.Source.read,Option.getD_none,min_eq_left (h.1.le.trans e)]
    exact l _ _ h.2 h.1 _
  · exact (congrFun (show a = fun _ => d from h) t).symm

def execute (m : ℕ) (xs : List Instr) (s : Store) (x : List Bool) :=
  ((xs.map (Instr.decode m)).flatMap Recipe.triple).foldl (evalGate x) s

structure Plan (G H : Ctx S) (u : ℕ) where
  code : List Instr
  bound : code.length ≤ u
  sub : G ≼ₛ H
  exactLen : H.len = G.len+code.length
  fresh : code.map Instr.dst = List.range' G.len code.length
  sound : ∀ {m : ℕ} {s : S → Store} (x : S → List Bool), Layout G s → H.len ≤ m →
    Layout H (fun t => execute m code (s t) (x t)) ∧
      ∀ t, (execute m code (s t) (x t)).out = (s t).out

def Plan.nil : Plan G G 0 :=
  ⟨[],le_rfl,.refl _,rfl,rfl,fun _ h _ => ⟨h,fun _ => rfl⟩⟩

def Plan.seq (p : Plan G H u) (q : Plan H K v) : Plan G K (u+v) := by
  refine ⟨p.code++q.code,by rw [List.length_append]; exact Nat.add_le_add p.bound q.bound,
    p.sub.trans q.sub,by rw [List.length_append,q.exactLen,p.exactLen,Nat.add_assoc],?_,?_⟩
  · rw [List.map_append,p.fresh,q.fresh,p.exactLen,List.range'_append_1,List.length_append]
  intro m s x h b
  obtain ⟨l,y⟩ := p.sound x h (q.sub.len.trans b)
  obtain ⟨g,z⟩ := q.sound x l b
  simp only [execute,List.map_append,List.flatMap_append,List.foldl_append] at *
  exact ⟨g,fun t => (z t).trans (y t)⟩

def Plan.weaken (p : Plan G H u) (e : u ≤ v) : Plan G H v :=
  ⟨p.code,p.bound.trans e,p.sub,p.exactLen,p.fresh,p.sound⟩

/-- A denotation of the finite source used to index a selector. No runtime
input to the stage is inspected while constructing the wiring. -/
@[macro_inline] def Known.signal (h : Known G a) : Sig S :=
  match h.src with
  | .lit b => fun _ => b
  | .cell i => G.signal i

theorem Known.signal_eq (h : Known G a) : h.signal = a := by
  rcases h with ⟨(i|d),v⟩
  · change i < G.len ∧ G.has i a at v
    exact G.agrees _ _ v.2
  · exact (show a = _ from v).symm

@[macro_inline] def Ctx.push (ka : Known G a) (kb : Known G b) (f : Bool → Bool → Bool) :
    Ctx S := by
  refine ⟨G.len+1,fun i x => (i = G.len ∧ x = fun t => f (a t) (b t)) ∨
    (i < G.len ∧ G.has i x),
    fun i => if i = G.len then fun t => f (ka.signal t) (kb.signal t) else G.signal i,?_⟩
  rintro i x (⟨rfl,rfl⟩|⟨l,h⟩)
  · simp [ka.signal_eq,kb.signal_eq]
  · rw [ite_eq_right l.ne]
    exact G.agrees _ _ h

@[macro_inline] def Known.inc (h : Known G a) (e : G ≼ₛ H) : Known H a := by
  refine ⟨h.src,?_⟩
  rcases h with ⟨(i|d),v⟩
  · change i < G.len ∧ G.has i a at v
    exact ⟨v.1.trans_le e.len,e.incl i a v.1 v.2⟩
  · exact v
@[macro_inline] def Known.up (h : Known G a) (p : Plan G H u) : Known H a := h.inc p.sub
@[macro_inline] def Word.up {f : S → ℕ} (h : Word G f) (p : Plan G H u) : Word H f :=
  fun i => (h i).up p
def kc (d : Bool) : Known G (fun _ => d) := ⟨.lit d,rfl⟩
def wc (d : ℕ) : Word G (fun _ => d) := fun _ => kc _

@[macro_inline] def gate (ka : Known G a) (kb : Known G b) (f : Bool → Bool → Bool) :
    Σ H, Plan G H 1 ×' Known H (fun t => f (a t) (b t)) := by
  refine ⟨Ctx.push ka kb f,⟨[⟨ka.src,kb.src,Recipe.table f,G.len⟩],le_rfl,
    ⟨Nat.le_succ _,fun i x l h => Or.inr ⟨l,h⟩⟩,rfl,rfl,?_⟩,
      ⟨.cell G.len,Nat.lt_succ_self _,Or.inl ⟨rfl,rfl⟩⟩⟩
  intro m s x l e
  change G.len+1 ≤ m at e
  have h : G.len ≤ m := by omega
  refine ⟨?_,fun t => by simp [execute,Recipe.triple,Recipe.load,evalGate,update]⟩
  rintro i d (⟨rfl,rfl⟩|⟨j,v⟩) _ t
  · simp [execute,Instr.decode,Recipe.triple,Recipe.load,evalGate,update,min_eq_left h,
      ka.read l h,kb.read l h]
  · simp [execute,Instr.decode,Recipe.triple,Recipe.load,evalGate,update,min_eq_left h,
      show (i : ℤ) ≠ G.len by omega,l i d v j]

end Net
end ExpLUTSaved.Uniform
