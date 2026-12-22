import PE.ExpLUT.Practical.CircuitPartial

/-! Emit canonical project codecs directly. A single guard read precedes
all writes. The guard persists in the accumulator even on an aborted run. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.RingNet
open Net Cslib BlockSampler
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
variable {S : Type} {G H : Ctx S} {q n m k u : ℕ}

open CoinLoader.Gates Turing SigabaNeo SigabaNeo.Encode FinitePE
variable {α β : Type}

def Encoded (c : Codec α) (G : Ctx S) (x : S → α) :=
  ∃ os : List (Sig S), (∀ a ∈ os, Known G a) ∧
    ∀ t, os.map (fun a => a t) = c.code.enc (x t)

theorem se (c : Codec α) : Stable (S := S) (Encoded c) := by
  rintro _ _ e _ ⟨os,w,h⟩
  exact ⟨os,fun a ha => (w a ha).inc e,h⟩

variable {a : Codec α} {b : Codec β} {x : S → α} {y : S → β}
theorem pair (h : Encoded a G x) (k : Encoded b G y) :
    Encoded (a.pair b) G (fun t => (x t,y t)) := by
  obtain ⟨os,w,e⟩ := h
  obtain ⟨ts,v,f⟩ := k
  refine ⟨os++ts,fun i hi => (List.mem_append.mp hi).elim (w i) (v i),fun t => ?_⟩
  rw [List.map_append,e,f]
  rfl

theorem encodeVec {z : S → Fin n → α} (h : ∀ i, Encoded a G (fun t => z t i)) :
    Encoded (a.vec n) G z := by
  choose os w e using h
  let l := Enum.list (α := Fin n)
  refine ⟨l.flatMap os,?_,fun t => ?_⟩
  · intro i hi
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
    exact w j _ hj
  · change _ = (l.map (z t)).flatMap a.code.enc
    simp only [List.map_flatMap,List.flatMap_map,e]

theorem encodePoly (hp : 0 < q) (hq : q ≤ 2^k) {z : S → Fin n → ZMod q}
    (h : Vec n Z G z) : Encoded (Codec.poly n q k hp hq) G z := by
  unfold Codec.poly
  apply encodeVec
  intro i
  refine ⟨Noise.Packed (fun t => (z t i).val) k,?_,fun t => ?_⟩
  · intro a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact h i j
  · rw [Noise.packed_eq, CDT.msb_actual]
    rfl

end
end ExpLUTSaved.RingNet

/-! A finite instruction format for the compiled Setup body and an executable
emitter. A binary operation stores four bits, never a function or a table
indexed by a word. Each source is a literal or a cell number. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Recipe
open Net RingNet CoinLoader.Gates Cslib Turing SigabaNeo

structure Source (n : ℕ) where
  addr : Fin (n+1)
  literal : Option Bool

def Source.read {n} (x : Source n) (d : Option Bool) := x.literal.getD (d.getD false)

structure Table where
  ff : Bool
  ft : Bool
  tf : Bool
  tt : Bool

def Table.apply (t : Table) (x y : Bool) :=
  if x then if y then t.tt else t.tf else if y then t.ft else t.ff

def table (f : Bool → Bool → Bool) := Table.mk (f false false) (f false true)
  (f true false) (f true true)

@[simp] theorem table_ok (f : Bool → Bool → Bool) (a b : Bool) :
    (table f).apply a b = f a b := by cases a <;> cases b <;> rfl

structure Step (n : ℕ) where
  a : Source n
  b : Source n
  fn : Table
  dst : Fin (n+1)

structure Body (n : ℕ) where
  steps : List (Step n)
  guard : Source n
  outputs : List (Source n)

variable {n m : ℕ}

def load (a : Source n) : Gate (n+1) :=
  ⟨a.addr,fun _ _ d => ⟨a.read d,false,none,none⟩⟩
def emitIf (a : Source n) : Gate (n+1) :=
  ⟨a.addr,fun b _ d => ⟨b,false,none,if b then some (a.read d) else none⟩⟩
def triple (s : Step n) : List (Gate (n+1)) :=
  [load s.a,
   ⟨s.b.addr,fun b _ d => ⟨s.fn.apply b (s.b.read d),false,none,none⟩⟩,
   ⟨s.dst,fun b _ _ => ⟨b,false,some (some b),none⟩⟩]
def emit (b : Body n) : List (Gate (n+1)) :=
  b.steps.flatMap triple ++ load b.guard :: b.outputs.map emitIf

theorem emit_length (b : Body n) :
    (emit b).length = b.steps.length*3 + (b.outputs.length+1) := by
  have h (l : List (Step n)) : (l.flatMap triple).length = l.length*3 := by
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,
                          Nat.add_comm]; rfl
  rw [emit,List.length_append,h,List.length_cons,List.length_map]

noncomputable section
variable {S : Type} {G H : Ctx S} {a ok : Sig S} {u : ℕ}
set_option maxHeartbeats 1600000

private theorem source {s : S → Store} (h : Layout G n s) (ha : Known G a) (hn : n ≤ m) :
    ∃ i : Source m, ∀ t, i.read ((s t).mem i.addr.val) = a t := by
  rcases ha with ha|⟨d,rfl⟩
  · obtain ⟨i,hi,e⟩ := h a ha
    exact ⟨⟨⟨i,by omega⟩,none⟩,e⟩
  · exact ⟨⟨0,some d⟩,fun _ => rfl⟩

theorem layout (p : Plan G H u) {s : S → Store} (hs : Layout G n s)
    (hn : n+u ≤ m) :
    ∃ gs : List (Step m), gs.length ≤ u ∧
      Layout H (n+u) (fun t => (gs.flatMap triple).foldl (evalGate []) (s t)) ∧
      ∀ t, ((gs.flatMap triple).foldl (evalGate []) (s t)).out = (s t).out := by
  induction p generalizing s n with
  | nil => exact ⟨[],by simp,hs,fun _ => rfl⟩
  | weaken _ e ih =>
    obtain ⟨gs,l,w⟩ := ih hs (by omega)
    refine ⟨gs,by omega,?_,w.2⟩
    intro a ha
    obtain ⟨i,hi,v⟩ := w.1 a ha
    exact ⟨i,by omega,v⟩
  | @op G a b ha hb f =>
    obtain ⟨i,ei⟩ := source hs ha (by omega : n ≤ m)
    obtain ⟨j,ej⟩ := source hs hb (by omega : n ≤ m)
    let gs : List (Step m) := [⟨i,j,table f,⟨n,by omega⟩⟩]
    refine ⟨gs,le_rfl,?_,fun t => by simp [gs,triple,load,evalGate,update]⟩
    intro d hd
    rcases Set.mem_insert_iff.mp hd with rfl|e
    · exact ⟨n,by omega,fun t => by simp [gs,triple,load,evalGate,update,ei,ej]⟩
    · obtain ⟨k,hk,v⟩ := hs d e
      exact ⟨k,by omega,fun t => by
        simp [gs,triple,load,evalGate,update,show (k : ℤ) ≠ n by omega,v]⟩
  | seq _ _ i j =>
    obtain ⟨gs,l,w,e⟩ := i hs (by omega)
    obtain ⟨ts,k,z,d⟩ := j w (by omega)
    refine ⟨gs++ts,by rw [List.length_append]; omega,?_,?_⟩
    · simp only [List.flatMap_append,List.foldl_append,← Nat.add_assoc]
      exact z
    · intro t
      rw [List.flatMap_append,List.foldl_append]
      exact (d t).trans (e t)

private theorem outs {s : S → Store} (hs : Layout G m s)
    (ho : ∀ t, (s t).acc = ok t) (os : List (Sig S)) (h : ∀ a ∈ os, Known G a) :
    ∃ gs : List (Source m), gs.length = os.length ∧ ∀ t,
      ((gs.map emitIf).foldl (evalGate []) (s t)).out =
        (s t).out ++ (if ok t then os.map (fun a => a t) else []) := by
  induction os generalizing s with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a os ih =>
    obtain ⟨i,e⟩ := source hs (h a (by simp)) le_rfl
    obtain ⟨gs,l,w⟩ := ih (s := fun t => evalGate [] (s t) (emitIf i)) hs ho
      (fun d hd => h d (by simp [hd]))
    refine ⟨i::gs,by simp [l],fun t => ?_⟩
    rw [List.map_cons,List.foldl_cons,w]
    cases he : ok t <;> simp [emitIf,evalGate,update,e,ho,he]

open FinitePE
theorem generate {α : Type} {c : Codec α} {run : List Bool → Option α}
    (p : Build (src m) u (Encoded c) (fun t => run t.val)) :
    ∃ b : Body (m+u), b.steps.length ≤ u ∧ b.outputs.length = c.bits ∧
      ∀ x t : List Bool, x.length ≤ 0 → t.length = m →
        eval x (emit b) t = (FinitePE.stage unitCode c m (fun _ => run)).eval x t := by
  obtain ⟨D,l,b,y,⟨os,v,h⟩,e⟩ := p
  let init (t : Tape m) : Store := {mem := tapeOfList t.val}
  have h0 : Layout (src m) m init := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,hi,fun t => by simp [init,tapeOfList_ofNat]⟩
  obtain ⟨gs,ll,w,f⟩ := layout l h0 le_rfl
  obtain ⟨i,r⟩ := source w b le_rfl
  let mid (t : Tape m) := (gs.flatMap triple).foldl (evalGate []) (init t)
  obtain ⟨ts,k,z⟩ := outs (s := fun t => evalGate [] (mid t) (load i))
    (ok := fun t : Tape m => (run t.val).isSome) w r os v
  have olen : os.length = c.bits := by
    let t : Tape m := ⟨List.replicate m false,by simp⟩
    simpa only [List.length_map,c.code.length] using congrArg List.length (h t)
  refine ⟨⟨gs,i,ts⟩,ll,k.trans olen,?_⟩
  intro x a hx ha
  have hx0 : x = [] := List.length_eq_zero_iff.mp (by omega)
  subst x
  let t : Tape m := ⟨a,ha⟩
  change ((gs.flatMap triple++load i::ts.map emitIf).foldl (evalGate []) (init t)).out =
    (FinitePE.stage unitCode c m (fun _ => run)).eval (unitCode.code.enc ()) a
  rw [List.foldl_append,List.foldl_cons,stage_eval]
  change ((ts.map emitIf).foldl _ (evalGate [] (mid t) (load i))).out = c.put (run t.val)
  rw [z,h]
  have empty : (evalGate [] (mid t) (load i)).out = [] := by
    simp [load,evalGate,update,mid,f,init]
  rw [empty,List.nil_append]
  by_cases hv : (run t.val).isSome
  · simp [e t hv,Codec.put]
  · simp [Option.not_isSome_iff_eq_none.mp hv,Codec.put]

end
end ExpLUTSaved.Recipe

namespace ExpLUTSaved.RingNet
open Net CoinLoader.Gates FinitePE
noncomputable section
variable {α : Type} {m u : ℕ}

theorem serialize {c : Codec α} {run : List Bool → Option α}
    (p : Build (src m) u (Encoded c) (fun t => run t.val)) :
    ∃ C : Circuit (FinitePE.stage unitCode c m (fun _ => run)),
      C.cells = m + u + 1 ∧ C.gates.length ≤ u*3+(c.bits+1) ∧
      (program C).compile.cost ≤ area m u (c.bits+1) := by
  obtain ⟨body,a,b,h⟩ := Recipe.generate (run := run) p
  let C : Circuit (FinitePE.stage unitCode c m (fun _ => run)) :=
    ⟨m+u+1,Recipe.emit body,h⟩
  have hlen : C.gates.length ≤ u*3+(c.bits+1) := by
    change (Recipe.emit body).length ≤ _
    rw [Recipe.emit_length,b]
    omega
  refine ⟨C,rfl,hlen,(cost_le C).trans ?_⟩
  unfold area costBound stateBound bound
  dsimp only [FinitePE.stage]
  gcongr

end
end ExpLUTSaved.RingNet
