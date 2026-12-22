import PE.ExpLUT.Practical.CircuitParse

/-! Load the fixed-width input prefix after the coin tape. Blank input cells become
false, with one extra bit recording whether the input length matched the codec exactly. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.EncNet
open Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}

open CoinLoader.Gates Turing

/-- The width is the expected length. The actual word may have any length. -/
structure RawInput (n : ℕ) where
  val : List Bool
abbrev Frame (m n : ℕ) := Tape m × RawInput n
def padded (t : Frame m n) := List.ofFn (fun i : Fin n => t.2.val[i.val]?.getD false)

def initial (m n : ℕ) : Ctx (Frame m n) :=
  {a | a ∈ pre Prod.fst (src m) ∨
    (∃ i, i < n ∧ a = fun t => t.2.val[i]?.getD false) ∨
      a = fun t => decide (t.2.val.length = n)}

theorem coins : pre Prod.fst (src m) ⊆ initial m n := fun _ h => Or.inl h

theorem parse {a : FinitePE.Codec α} {W : Ctx (Frame m a.bits) → (Frame m a.bits → α) → Prop}
    (h : Parser a W u) :
    Build (initial m a.bits) (u+verifyCost a.bits) W (fun t => a.get t.2.val) := by
  apply h.checked (x := padded) _ (Or.inl (Or.inr (Or.inr rfl)))
  · intro t ht
    apply List.ext_getElem
    · simp [padded,ht]
    · intro i hi hj
      simp [padded,List.getElem?_eq_getElem hj]
  · refine ⟨by simp [padded],?_⟩
    intro i hi
    refine Or.inl (Or.inr (Or.inl ⟨i,hi,?_⟩))
    funext t
    simp [padded,hi]

def copy (m r : ℕ) : (j : ℕ) → m+j ≤ r → List (Gate (r+1))
  | 0,_ => [⟨0,fun _ _ _ => {acc := true}⟩]
  | j+1,h => copy m r j (by omega) ++
      [⟨⟨m+j,by omega⟩,fun _ b _ =>
        {acc := b.isSome,consume := true,write := some (some (b.getD false))}⟩]

theorem copy_length (h : m+n ≤ r) : (copy m r n h).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copy,ih]

def loaded (h : m+n ≤ r) (x c : List Bool) :=
  (copy m r n h).foldl (evalGate x) {mem := tapeOfList c}

theorem copy_spec (h : m+n ≤ r) (x c : List Bool) :
    let s := loaded h x c
    s.cursor = n ∧ s.out = [] ∧ s.acc = decide (n ≤ x.length) ∧
    (∀ i : ℕ, i < m → s.mem i = tapeOfList c i) ∧
    ∀ j : ℕ, j < n → s.mem ((m+j : ℕ) : ℤ) = some (x[j]?.getD false) := by
  induction n with
  | zero => simp [loaded,copy,evalGate,update]
  | succ n ih =>
    have hn : m+n ≤ r := by omega
    obtain ⟨a,b,_,d,e⟩ := ih hn
    have hh : x[n]?.isSome = decide (n+1 ≤ x.length) := by
      by_cases hi : n < x.length
      · simp [hi]
      · simp [hi]
    simp only [loaded,copy,List.foldl_append,List.foldl_cons,List.foldl_nil,evalGate,update]
    unfold loaded at a b d e
    rw [a,b,hh]
    refine ⟨rfl,rfl,rfl,?_,?_⟩
    · intro i hi
      rw [Function.update_of_ne (by omega)]
      exact d i hi
    · intro j hj
      by_cases h : j = n
      · subst j; simp
      rw [Function.update_of_ne (by omega)]
      exact e j (by omega)

def readAll (h : m+n ≤ r) : List (Gate (r+1)) :=
  copy m r n h ++ [⟨⟨m+n,by omega⟩,fun a b _ => {acc := a,write := some (some (a && b.isNone))}⟩]

def startStore (h : m+n ≤ r) (t : Frame m n) :=
  (readAll h).foldl (evalGate t.2.val) {mem := tapeOfList t.1.val}

theorem start_spec (h : m+n ≤ r) :
    Layout (initial m n) (m+n+1) (startStore h) ∧ ∀ t, (startStore h t).out = [] := by
  have spec (t : Frame m n) := copy_spec h t.2.val t.1.val
  have mem (t : Frame m n) : (startStore h t).mem =
      Function.update (loaded h t.2.val t.1.val).mem ((m+n : ℕ) : ℤ)
        (some (decide (t.2.val.length = n))) := by
    have he : ((loaded h t.2.val t.1.val).acc &&
        t.2.val[(loaded h t.2.val t.1.val).cursor]?.isNone) =
          decide (t.2.val.length = n) := by
      rw [(spec t).1,(spec t).2.2.1]
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    rw [←he]
    simp only [startStore,readAll,List.foldl_append]
    rfl
  constructor
  · intro a ha
    rcases ha with ⟨_,⟨i,hi,rfl⟩,rfl⟩|⟨j,hj,rfl⟩|rfl
    · refine ⟨i,by omega,fun t => ?_⟩
      rw [mem,Function.update_of_ne (by omega),(spec t).2.2.2.1 i hi,tapeOfList_ofNat]
      rfl
    · refine ⟨m+j,by omega,fun t => ?_⟩
      rw [mem,Function.update_of_ne (by omega),(spec t).2.2.2.2 j hj]
      rfl
    · exact ⟨m+n,by omega,fun t => by rw [mem,Function.update_self]; rfl⟩
  · intro t
    simp only [startStore,readAll,List.foldl_append,List.foldl_cons,List.foldl_nil,evalGate,update,
      Option.toList_none,List.append_nil]
    exact (spec t).2.1

private theorem locate {s : S → Store} (h : Layout G n s) {a : Sig S} (ha : Known G a) :
    ∃ i : Fin (n+1), ∃ f : Option Bool → Bool, ∀ t, f ((s t).mem i.val) = a t := by
  rcases ha with ha|⟨d,rfl⟩
  · obtain ⟨i,hi,e⟩ := h a ha
    exact ⟨⟨i,by omega⟩,fun b => b.getD false,e⟩
  · exact ⟨0,fun _ => d,fun _ => rfl⟩

private theorem outs {s : S → Store} {ok : Sig S} (hs : Layout G m s)
    (ho : ∀ t, (s t).acc = ok t) (x : S → List Bool)
    (os : List (Sig S)) (h : ∀ a ∈ os, Known G a) :
    ∃ gs : List (Gate (m+1)), gs.length = os.length ∧ ∀ t,
      (gs.foldl (evalGate (x t)) (s t)).out =
        (s t).out ++ (if ok t then os.map (fun a => a t) else []) := by
  induction os generalizing s with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a os ih =>
    obtain ⟨i,f,e⟩ := locate hs (h a (by simp))
    let g : Gate (m+1) := ⟨i,fun b _ v => {acc := b,emit := if b then some (f v) else none}⟩
    obtain ⟨gs,l,w⟩ := ih (s := fun t => evalGate (x t) (s t) g) hs ho
      (fun d hd => h d (by simp [hd]))
    refine ⟨g::gs,by simp [l],fun t => ?_⟩
    rw [List.foldl_cons,w]
    cases he : ok t <;> simp [g,evalGate,update,e,ho,he]

private theorem ignoreInput (l : List (Recipe.Step n)) (s : Store) (x : List Bool) :
    ((l.flatMap Recipe.triple).foldl (evalGate x) s) =
      ((l.flatMap Recipe.triple).foldl (evalGate []) s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,List.foldl_append,List.foldl_append,ih]; rfl

def cells (m n u : ℕ) := m+n+1+u+1
def gates (n u r : ℕ) := n+2+u*3+1+r
def charge (m n u r : ℕ) :=
  let b := gates n u r * (2*cells m n u+1)+1
  let s := 2*(m+1)+b*2
  m+(m+2+b)+6*s*3*(8+s)

def AllWords {s : Stage} (C : Circuit s) :=
  ∀ x a : List Bool, a.length = s.coinCount → eval x C.gates a = s.eval x a

/-- The generated transition table depends on the gates and coin count.
Re-indexing just the input bound leaves that same compiled machine intact. -/
theorem allLaw {s : Stage} {C : Circuit s} (h : AllWords C) (x : List Bool) :
    (program C).compile.run x = s.law x ∧
    ∀ c pad : List Bool, c.length = s.coinCount →
      pad.length = s.coinCount+2+(program C).time →
      FiniteTM.replay (program C).compile x (c++pad) = pure (true,s.eval x c) := by
  let D : Circuit {s with inputBound := x.length} :=
    ⟨C.cells,C.gates,fun y c _ hc => h y c hc⟩
  exact ⟨(program D).run x le_rfl,fun c pad hc hp => (program D).fixed x c pad le_rfl hc hp⟩

theorem compile {s : Stage} {c : FinitePE.Codec α}
    {run : Frame s.coinCount s.inputBound → Option α}
    (p : Build (initial s.coinCount s.inputBound) u (Encoded c) run)
    (he : ∀ t, c.put (run t) = s.eval t.2.val t.1.val) :
    ∃ C : Circuit s, C.cells = cells s.coinCount s.inputBound u ∧
      C.gates.length ≤ gates s.inputBound u c.bits ∧
      (program C).compile.cost ≤ charge s.coinCount s.inputBound u c.bits ∧ AllWords C := by
  obtain ⟨D,l,b,y,⟨os,v,h⟩,e⟩ := p
  let m := s.coinCount
  let n := s.inputBound
  let r := m+n+1+u
  have hr : m+n ≤ r := by unfold r; omega
  obtain ⟨h0,empty⟩ := start_spec hr
  obtain ⟨gs,ll,w,f⟩ := Recipe.layout l h0 le_rfl
  obtain ⟨i,op,d⟩ := locate w b
  let g : Gate (r+1) := ⟨i,fun _ _ z => {acc := op z}⟩
  let mid (t : Frame m n) := (gs.flatMap Recipe.triple).foldl (evalGate []) (startStore hr t)
  obtain ⟨ts,j,z⟩ := outs (s := fun t => evalGate t.2.val (mid t) g)
    (ok := fun t => (run t).isSome) w d (fun t => t.2.val) os v
  let body := readAll hr ++ gs.flatMap Recipe.triple ++ g::ts
  have ok : ∀ x a : List Bool, a.length = m → eval x body a = s.eval x a := by
      intro x a ha
      let t : Frame m n := (⟨a,ha⟩,⟨x⟩)
      change ((readAll hr ++ gs.flatMap Recipe.triple ++ g::ts).foldl (evalGate x)
        {mem := tapeOfList a}).out = _
      rw [List.foldl_append,List.foldl_append,ignoreInput,List.foldl_cons]
      change (ts.foldl (evalGate t.2.val) (evalGate t.2.val (mid t) g)).out = _
      rw [z,h]
      have ho : (evalGate t.2.val (mid t) g).out = [] := by
        simp only [g,evalGate,update,mid,Option.toList_none,List.append_nil,f,empty]
      rw [ho,List.nil_append,← show c.put (run t) = _ from he t]
      by_cases hv : (run t).isSome
      · simp [e t hv,FinitePE.Codec.put]
      · simp [Option.not_isSome_iff_eq_none.mp hv,FinitePE.Codec.put]
  let C : Circuit s := ⟨r+1,body,fun x a _ ha => ok x a ha⟩
  have olen : os.length = c.bits := by
    let t : Frame m n := (⟨List.replicate m false,by simp⟩,⟨[]⟩)
    simpa only [List.length_map,c.code.length] using congrArg List.length (h t)
  have hlen : C.gates.length ≤ gates n u c.bits := by
    have aux (l : List (Recipe.Step r)) : (l.flatMap Recipe.triple).length = l.length*3 := by
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,
                            Nat.add_comm]; rfl
    change (readAll hr ++ gs.flatMap Recipe.triple ++ g::ts).length ≤ _
    rw [List.length_append,List.length_append,readAll,List.length_append,copy_length,aux,
      List.length_singleton,List.length_cons,j,olen]
    unfold gates
    omega
  refine ⟨C,rfl,hlen,(cost_le C).trans ?_,ok⟩
  unfold charge costBound stateBound bound
  dsimp only
  gcongr <;> exact le_rfl

end
end ExpLUTSaved.EncNet
