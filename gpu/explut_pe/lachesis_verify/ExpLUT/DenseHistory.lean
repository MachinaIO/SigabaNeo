import ExpLUT.DensePublication

/-! Transport one concrete schedule through the whole prefix. A wait clears
private storage. Host copies, projection and packet formation only depend on
lookups in the published heap, never on hash table traversal order. -/
namespace ExpLUT
open LachesisReplayLink
namespace Dense

private def Same (x y : Option Memory) := x.map rep = y.map rep

private theorem seqSame {A C : Type} (f : A → C) {a b : Option Memory}
    {u v : Memory → Option A} (eq : Same a b)
    (more : ∀ x y, rep x = rep y → (u x).map f = (v y).map f) :
    (a.bind u).map f = (b.bind v).map f := by
  cases a <;> cases b <;> simp [Same] at eq ⊢
  exact more _ _ eq

private theorem foldSame {f g : Memory → Nat → Option Memory} {x y : Memory}
    {xs : List Nat} (eq : rep x = rep y)
    (step : ∀ i a b, rep a = rep b → Same (f a i) (g b i)) :
    Same (xs.foldlM f x) (xs.foldlM g y) := by
  induction xs generalizing x y with
  | nil => exact congrArg some eq
  | cons i is ih =>
    rw [List.foldlM_cons,List.foldlM_cons]
    exact seqSame rep (step i _ _ eq) (fun _ _ h => ih h)

private def observeStep : ForInStep Memory → ForInStep ExpLUTReplay.Bytes
  | .yield m => .yield (rep m)
  | .done m => .done (rep m)

private theorem loopSame {f g : Nat → Memory → Option (ForInStep Memory)} {x y : Memory}
    {r : Std.Legacy.Range} (eq : rep x = rep y)
    (step : ∀ i a b, rep a = rep b →
      (f i a).map observeStep = (g i b).map observeStep) :
    Same (forIn r x f) (forIn r y g) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' _ _ _ = xs
  induction xs generalizing x y with
  | nil => exact congrArg some eq
  | cons i is ih =>
    rw [List.forIn_cons,List.forIn_cons]
    have he := step i _ _ eq
    cases a : f i x with
    | none =>
      cases b : g i y <;> simp [a,b] at he ⊢
      rfl
    | some a' =>
      cases b : g i y with
      | none => simp [a,b] at he
      | some b' =>
        cases a' <;> cases b' <;> simp [a,b,observeStep] at he
        · exact congrArg some he
        · exact ih he

private theorem putSame {x y : Memory} (eq : rep x = rep y) (h : Heap) (dst : Nat)
    (v : Fin 256) : Same (put h x dst v) (put h y dst v) := by
  unfold put Same
  cases loc : Replay.location h dst with
  | none => rfl
  | some l =>
    change some (rep (x.insert l v)) = some (rep (y.insert l v))
    apply congrArg some
    funext k
    unfold rep ExpLUTReplay.Transfer.Rep
    rw [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_insert]
    exact congrArg (fun z => if l == key k then some v else z) (congrFun eq k)

private theorem copySame {x y : Memory} (eq : rep x = rep y) (h : Heap) (dst src len : Nat) :
    Same (copy h x dst src len) (copy h y dst src len) := by
  unfold copy
  rw [(replay_observe h eq).2]
  apply foldSame eq
  intro i a b hab
  cases Replay.snapshot h y (src+i) with
  | none => rfl
  | some v => exact putSame hab h _ v

private theorem prepareSame (p : Layout) (s : Shape) {x y : Memory} (eq : rep x = rep y) :
    Same (prepare p s x) (prepare p s y) := by
  have downEq : down p s x = down p s y := by
    funext a i
    unfold down
    rw [(replay_observe p.heap eq).1,(replay_observe p.heap eq).2]
  unfold prepare
  rw [downEq]
  apply seqSame rep
  · apply loopSame eq
    intro j a b h
    exact seqSame observeStep (copySame h _ _ _ _) (fun _ _ e =>
      congrArg some (congrArg ForInStep.yield e))
  intro x₁ y₁ h₁
  apply seqSame rep
  · apply loopSame h₁
    intro a x₂ y₂ h₂
    apply seqSame observeStep
    · apply loopSame h₂
      intro i x₃ y₃ h₃
      cases down p s y (p.pk + a * poly s) i with
      | none => rfl
      | some v =>
        apply seqSame observeStep
        · apply loopSame h₃
          intro t x₄ y₄ h₄
          cases v[t]? with
          | none => rfl
          | some value =>
            apply seqSame observeStep
            · apply loopSame h₄
              intro j x₅ y₅ h₅
              apply seqSame observeStep
              · apply loopSame h₅
                intro k x₆ y₆ h₆
                exact seqSame observeStep (putSame h₆ _ _ _) (fun _ _ e =>
                  congrArg some (congrArg ForInStep.yield e))
              · exact fun _ _ e => congrArg some (congrArg ForInStep.yield e)
            · exact fun _ _ e => congrArg some (congrArg ForInStep.yield e)
        · exact fun _ _ e => congrArg some (congrArg ForInStep.yield e)
    · exact fun _ _ e => congrArg some (congrArg ForInStep.yield e)
  · exact fun _ _ e => congrArg some e

private theorem hostSame (p : Layout) (s : Shape) {x y : Memory} (eq : rep x = rep y)
    (op : HostWork) : Same (host p s x op) (host p s y op) := by
  cases op with
  | keyPrepare => exact prepareSame p s eq
  | saveBranch | initCT => exact copySame eq _ _ _ _
  | checkFactor | checkSample =>
    have effect (a k : Nat) : allSet p x a k = allSet p y a k := by
      unfold allSet
      rw [(replay_observe p.heap eq).1]
    simp only [host,effect]
    split
    · exact congrArg some eq
    · rfl
  | _ => exact congrArg some eq

/-- A different permutation may be chosen at every grid. -/
structure Orders where
  lanes : Stage → Work → Nat → List Nat
  perm : ∀ st op n, (List.range ((n+31)/32*32)).Perm (lanes st op n)

inductive Permuted (p : Plan) (s : Shape) (orders : Orders) : List Job → Memory → Memory → Prop
  | nil (m) : Permuted p s orders [] m m
  | cpu {st op tail m n u} : host p.toLayout s m op = some n →
      Permuted p s orders tail n u → Permuted p s orders ((st,.host op) :: tail) m u
  | gpu {st op count tail m n u k ws} : packet p.toLayout s st m op = some (k,ws) →
      ((batch p k ws count).launch p.heap).Admits (p.kernel k) →
      Replay.Published (batch p k ws count) p.heap (orders.lanes st op count) m n →
      Permuted p s orders tail n u → Permuted p s orders ((st,.grid op count) :: tail) m u

private theorem reorder {p s js m n} (history : SafeSteps p s js m n) (orders : Orders) :
    ∀ x, rep x = rep m → ∃ y, Permuted p s orders js x y ∧ rep y = rep n := by
  induction history with
  | nil => exact fun x e => ⟨x,.nil x,e⟩
  | @cpu st op tail m n u hostOk _ ih =>
    intro x eq
    have h := hostSame p.toLayout s eq op
    unfold Same at h
    rw [hostOk] at h
    cases hx : host p.toLayout s x op with
    | none => simp [hx] at h
    | some z =>
      obtain ⟨y,rest,endEq⟩ := ih z (by simpa [hx] using h)
      exact ⟨y,.cpu hx rest,endEq⟩
  | @gpu st op count tail m n u k ws pkt legal _ safe _ ih =>
    intro x eq
    have same : packet p.toLayout s st x op = some (k,ws) := by
      unfold packet at pkt ⊢
      rw [(replay_observe p.heap eq).2]
      exact pkt
    obtain ⟨_,grid⟩ := safe
    obtain ⟨z,pub,mid⟩ := replay_rebase grid (orders.perm st op count) eq
    obtain ⟨y,rest,endEq⟩ := ih z mid
    exact ⟨y,.gpu same legal pub rest,endEq⟩

end Dense

theorem dense_reorder {p : Dense.Plan} {s : Shape} {n : Memory}
    (safe : SafeSteps p s (Dense.beforeDecode s) {} n) (orders : Dense.Orders) :
    ∃ y, Dense.Permuted p s orders (Dense.beforeDecode s) {} y ∧
      rep y = rep n ∧ Replay.stored p.heap y = Replay.stored p.heap n ∧
      Replay.snapshot p.heap y = Replay.snapshot p.heap n ∧
      Dense.phase p.toLayout s y = Dense.phase p.toLayout s n := by
  obtain ⟨y,path,eq⟩ := Dense.reorder safe orders {} rfl
  obtain ⟨stored,snap⟩ := replay_observe p.heap eq
  refine ⟨y,path,eq,stored,snap,?_⟩
  unfold Dense.phase Dense.phaseBase Replay.withRows
  change Replay.stored p.toLayout.heap y = Replay.stored p.toLayout.heap n at stored
  change Replay.snapshot p.toLayout.heap y = Replay.snapshot p.toLayout.heap n at snap
  rw [stored,snap]

#print axioms dense_reorder

theorem dense_permuted {p : Dense.Plan} {s : Shape} {n : Memory}
    (profile : s.dense) (ran : Dense.executePrefix p s = some n)
    (body : Dense.Classified p s) (orders : Dense.Orders) :
    ∃ y, Dense.Permuted p s orders (Dense.beforeDecode s) {} y ∧
      rep y = rep n ∧ Replay.stored p.heap y = Replay.stored p.heap n ∧
      Replay.snapshot p.heap y = Replay.snapshot p.heap n ∧
      Dense.phase p.toLayout s y = Dense.phase p.toLayout s n :=
  dense_reorder (dense_publication profile ran body) orders

#print axioms dense_permuted
end ExpLUT
