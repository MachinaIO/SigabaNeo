import ExpLUT.ReplayTransport
import ExpLUT.DenseLane

/-! The actual Lachesis heap and thread certificates, with a sparse byte overlay.
Reordering preserves all heap lookups and the absolute-address snapshot. -/
namespace LachesisReplayLink

open ExpLUT ExpLUTReplay ExpLUTReplay.Transfer

def key : Loc → Lachesis.Front.Loc
  | .heap k j => .heap k j
  | .byte v p j => .byte v p j

abbrev Memory := Replay.Bytes
abbrev rep := Rep key

def initial (init : Lachesis.Front.Loc → Lachesis.Val) : Bytes := fun x =>
  match init (key x) with
  | .num n => if h : n < 256 then some ⟨n,h⟩ else none
  | _ => none

def plain (e : ExpLUTReplay.Event) := e.expect = none ∨ e.store = none

def encode (e : ExpLUTReplay.Event) : Lachesis.Ev Lachesis.Front.Loc :=
  match e.expect,e.store with
  | some n,none => .acc ⟨e.locs.map key, .read .weak .ret (.num n)⟩
  | none,some n => .acc ⟨e.locs.map key, .write .weak n⟩
  | _,_ => .exit

def step (s : StepOut) : Lachesis.StepOut Lachesis.Front.Loc :=
  ⟨s.own.map (List.map encode),[]⟩

def Supported (ss : List StepOut) :=
  ∀ s ∈ ss, ∀ e ∈ s.own.flatten, plain e

abbrev Heap := List Lachesis.Front.Alloc

def controlAt (e : E) (rs : List (Lachesis.StepOut Lachesis.Front.Loc))
    (f : Replay.Frame) :=
  Lachesis.Run e e.start rs (f.view e) ∧
  Lachesis.RunBy (fun a out b => a.fault = false ∧ Lachesis.Valid e a out b ∧
    Forced e a out b (Replay.input e a)) e.start rs (f.view e) ∧
  (f.view e).pc = e.code.length ∧ (f.view e).fault = false

/-- Address policy over actual allocation indices and offsets. -/
structure Policy where
  writes : Nat → Nat → Nat → Prop
  touches : Nat → Nat → Nat → Prop
  exclude : ∀ i j k off, i ≠ j → writes i k off → ¬ touches j k off

def privatePlace (d i : Nat) := some (i/d, some (i%d))

def machine (b : Replay.Batch) (h : Heap) (p : Policy) : Machine Memory where
  grid := b.grid
  dim := b.dim
  order := b.order
  initial := initial (b.init h)
  rep := rep
  wait := Replay.heapOnly
  control i ss := Supported ss ∧ ∃ f, controlAt (b.env h i) (ss.map step) f
  commit m ss := (ss.map step).foldlM (Replay.publish (b.init h)) m
  write i l := match l with
    | .heap k j => p.writes i k j
    | .byte _ place _ => place = privatePlace b.dim i
  touch i l := match l with
    | .heap k j => p.touches i k j
    | .byte _ place _ => place = none ∨ place = privatePlace b.dim i

/-- The starting map is reached from the actual grid input by exactly the
preceding physical lanes. In particular no arbitrary parameter overlay is
quantified over. -/
def AtLane (b : Replay.Batch) (h : Heap) (start : Memory) (i : Nat) (m : Memory) :=
  ∃ pre post, b.order = pre ++ i :: post ∧ Dense.Earlier b h pre start m

def AtGrid (p : Dense.Plan) (s : Shape) (st : Stage) (op : Work) (n : Nat) (m : Memory) :=
  ∃ pre post, Dense.beforeDecode s = pre ++ (st,.grid op n) :: post ∧
    Dense.Steps p s pre {} m

/-- Only a trace classification obligation. Does not require any reordered
execution, or even a trace chosen in advance for each lane. -/
def Covered (b : Replay.Batch) (h : Heap) (p : Policy) (start : Memory) :=
  ∀ i, i < b.grid*b.dim → ∀ rs f,
    controlAt (b.env h i) (rs ++ [ExpLUT.done]) f →
    ∀ m n, AtLane b h start i m → (rs ++ [ExpLUT.done]).foldlM (Replay.publish (b.init h)) m = some n →
    ∃ t : List StepOut, rs = t.map step ∧ Supported (t ++ [ExpLUTReplay.done]) ∧
      Fits (machine b h p) i (t ++ [ExpLUTReplay.done])

def Result (b : Replay.Batch) (h : Heap) (p : Policy) (m n : Memory) :=
  ∃ t : Trace,
    let a := Transfer.batch (machine b h p) t
    Published a b.order (rep m) (rep n) ∧ Separated (serial a b.order) ∧
    (∀ order, b.order.Perm order → ∃ u,
      Replay.Published b h order m u ∧ rep u = rep n ∧
      Replay.stored h u = Replay.stored h n ∧ Replay.snapshot h u = Replay.snapshot h n) ∧
    (∀ ys, Weave (serial a b.order) ys → Interleaved a ys (rep m) (rep n))

def absAddr (h : Heap) (k j : Nat) := ((h[k]?).map (·.base)).getD 0 + j

/-- Heap coordinates are taken from the actual launch. Both subscripted
private storage and shared read-only parameters are handled in machine. -/
def arrays (h : Heap) (s : Shape) (op : Work) (count : Nat) (base : Nat → Nat)
    (r : Arena) (ok : PEAllocation r (peArrays s base count op)) : Policy where
  writes i k j := peOwn (peArrays s base count op) count i (absAddr h k j)
  touches i k j := peRead (peArrays s base count op) count i (absAddr h k j)
  exclude _ _ _ _ ne w := (pe_disjoint ok ne w).2.2.2

/-- The real decoder has just one active lane. No partition of its heap
accesses is needed. All other lanes must be heap-silent. -/
def single : Policy where
  writes i _ _ := i = 0
  touches i _ _ := i = 0
  exclude _ _ _ _ ne hi hj := ne (hi.trans hj.symm)

def HasLayout (h : Heap) (s : Shape) (op : Work) (count : Nat) (b : Replay.Batch) (start : Memory) :=
  ∃ base r, ∃ ok : PEAllocation r (peArrays s base count op),
    Covered b h (arrays h s op count base r ok) start

def PrefixCoverage (p : Dense.Plan) (s : Shape) :=
  ∀ st op count m, AtGrid p s st op count m →
    ∀ k ws, Dense.packet p.toLayout s st m op = some (k,ws) →
    HasLayout p.heap s op count (Dense.batch p k ws count) m

inductive SafeSteps (p : Dense.Plan) (s : Shape) : List Dense.Job → Memory → Memory → Prop
  | nil (m) : SafeSteps p s [] m m
  | cpu {st op tail m n u} : Dense.host p.toLayout s m op = some n →
      SafeSteps p s tail n u → SafeSteps p s ((st,.host op) :: tail) m u
  | gpu {st op count tail m n u k ws} : Dense.packet p.toLayout s st m op = some (k,ws) →
      ((Dense.batch p k ws count).launch p.heap).Admits (p.kernel k) →
      Replay.Published (Dense.batch p k ws count) p.heap (Dense.batch p k ws count).order m n →
      (∃ policy, Result (Dense.batch p k ws count) p.heap policy m n) →
      SafeSteps p s tail n u → SafeSteps p s ((st,.grid op count) :: tail) m u

end LachesisReplayLink

open ExpLUT LachesisReplayLink

def ExpLUTLachesisLink : Prop :=
  (∀ (b : Replay.Batch) h p m n, b.order.Nodup → Covered b h p m → Replay.Published b h b.order m n →
    Result b h p m n) ∧
  (∀ p s n, Dense.executePrefix p s = some n → PrefixCoverage p s →
    SafeSteps p s (Dense.beforeDecode s) {} n) ∧
  (∀ (b : Replay.Batch) h m n, b.order = List.range 32 → Covered b h single m →
    Replay.serial b h b.order m = .ok n → Result b h single m n)

namespace LachesisReplayLink

open ExpLUT ExpLUTReplay ExpLUTReplay.Transfer

private theorem inj : Function.Injective key := by
  intro x y h
  cases x <;> cases y <;> simp_all [key]

private theorem get (init : Lachesis.Front.Loc → Lachesis.Val) (m : Memory) (x : Loc) :
    Replay.getByte init m (key x) = getByte (initial init) (rep m) x := by
  unfold Replay.getByte getByte rep Rep initial
  cases h : m[key x]? with
  | some v => rfl
  | none =>
    cases h' : init (key x) with
    | num n => by_cases hn : n < 256 <;> simp [hn]
    | _ => rfl

private theorem read (init : Lachesis.Front.Loc → Lachesis.Val) (m : Memory) (xs : List Loc) :
    Replay.readLE init m (xs.map key) = readLE (initial init) (rep m) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, Replay.readLE, readLE, get, ih]

private theorem write (hash : HashLaws) (m : Memory) (xs : List Loc) (v : Nat) :
    rep (Replay.writeLE m (xs.map key) v) = writeLE (rep m) xs v := by
  induction xs generalizing m v with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, Replay.writeLE, writeLE, ih]
    unfold rep
    rw [(hash _ key inj m).1]

private theorem eventMap (hash : HashLaws) (init : Lachesis.Front.Loc → Lachesis.Val)
    (e : ExpLUTReplay.Event) (support : plain e) (m : Memory) :
    (Replay.event init m (encode e)).map rep = event (initial init) (rep m) e := by
  rcases e with ⟨ls,ex,st⟩
  cases ex <;> cases st
  · rfl
  · exact congrArg some (write hash m ls _)
  · simp only [encode, Replay.event, read, event, Event.enabled, Event.put, guard]
    split <;> simp_all
  · simp [plain] at support

private theorem stepMap (tr : ExpLUTReplayTransport) (init : Lachesis.Front.Loc → Lachesis.Val)
    (s : StepOut) (support : ∀ e ∈ s.own.flatten, plain e) (m : Memory) :
    (Replay.publish init m (step s)).map rep = publish (initial init) (rep m) s := by
  have h := tr.2.1 Memory ExpLUTReplay.Event _ rep encode (Replay.event init)
    (event (initial init)) s.own.flatten
    (fun e he => eventMap tr.1 init e (support e he)) m
  rw [List.map_flatten] at h
  exact h

private theorem laws (tr : ExpLUTReplayTransport) (b : Replay.Batch) (h : Heap) (p : Policy) :
    Refines (machine b h p) := by
  constructor
  · intro m
    exact (tr.1 _ key inj m).2 (fun l => l matches .heap ..)
      (fun _ _ => rfl) (fun _ _ _ => rfl)
  · intro i ss control m
    exact tr.2.1 _ _ _ rep step (Replay.publish (b.init h))
      (publish (initial (b.init h))) ss (fun s hs => stepMap tr _ s (control.1 s hs)) m
  · intro i j l ne w r
    cases l with
    | heap k off => exact p.exclude _ _ _ _ ne w r
    | byte v place off =>
      change place = privatePlace b.dim i at w
      change place = none ∨ place = privatePlace b.dim j at r
      rcases r with r | r
      · rw [r] at w
        contradiction
      · have eq := w.symm.trans r
        simp only [privatePlace, Option.some.injEq, Prod.mk.injEq] at eq
        apply ne
        calc
          i = b.dim * (i/b.dim) + i%b.dim := (Nat.div_add_mod i b.dim).symm
          _ = j := by rw [eq.1,eq.2,Nat.div_add_mod]

private theorem snoc {b h pre x m i r} (path : Dense.Earlier b h pre x m)
    (hi : i < b.grid * b.dim)
    (ok : Replay.Complete (b.env h i) (b.init h) (b.env h i).start m r) :
    Dense.Earlier b h (pre ++ [i]) x r.bytes := by
  induction path with
  | nil => exact .next hi ok (.nil _)
  | next hj head _ ih => exact .next hj head (ih ok)

private theorem lower {b h p start is m n} (cover : Covered b h p start)
    (pub : Replay.Published b h is m n) :
    ∀ pre, b.order = pre ++ is → Dense.Earlier b h pre start m →
      Source (machine b h p) is m n := by
  induction pub with
  | wait => exact fun _ _ _ => .wait _
  | @next i is x y r hi ok _ ih =>
    intro pre order earlier
    have next := ih (pre ++ [i]) (by simpa using order) (snoc earlier hi ok)
    obtain ⟨rs,run,force,mem,pc,clean⟩ := ok
    have ctl : controlAt (b.env h i) (rs ++ [ExpLUT.done]) r.frame :=
      ⟨run,force,pc,clean⟩
    obtain ⟨t,rfl,sup,fit⟩ := cover i hi _ _ ctl _ _ ⟨pre,is,order,earlier⟩ mem
    have map : (t ++ [ExpLUTReplay.done]).map step = t.map step ++ [ExpLUT.done] := by
      rw [List.map_append]; rfl
    rw [← map] at ctl mem
    exact .next t hi ⟨⟨sup,r.frame,ctl⟩,fit⟩ mem next

private theorem raisePub {b h p is m n} (src : Source (machine b h p) is m n) :
    Replay.Published b h is m n := by
  induction src with
  | wait => exact .wait _
  | @next i is x y z t hi ok mem _ ih =>
    obtain ⟨⟨_,f,run,force,pc,clean⟩,_⟩ := ok
    refine .next (r := ⟨f,y⟩) hi ⟨t.map step,?_,?_,?_,pc,clean⟩ ih
    · rw [List.map_append] at run
      exact run
    · rw [List.map_append] at force
      exact force
    · change ((t ++ [ExpLUTReplay.done]).map step).foldlM (Replay.publish (b.init h)) x = some y at mem
      rw [List.map_append] at mem
      exact mem

private theorem stored_eq (h : Heap) {u n : Memory} (eq : rep u = rep n) :
    Replay.stored h u = Replay.stored h n := by
  funext addr
  unfold Replay.stored
  cases hl : Replay.location h addr with
  | none => rfl
  | some l =>
    unfold Replay.location Lachesis.Front.KLaunch.allocLoc at hl
    rw [ite_eq_left (Nat.mod_one _)] at hl
    obtain ⟨⟨a,k⟩,_,hk⟩ := List.exists_of_findSome?_eq_some hl
    dsimp at hk
    split at hk
    · cases hk
      exact congrFun eq (.heap k (addr-a.base))
    · contradiction

private theorem gridSource (tr : ExpLUTReplayTransport) (b : Replay.Batch) (h : Heap)
    (p : Policy) (m n : Memory) (nd : b.order.Nodup)
    (src : Source (machine b h p) b.order m n) : Result b h p m n := by
  obtain ⟨t,orig,sep,perm,weave⟩ := tr.2.2 _ _ (laws tr b h p) nd m n src
  refine ⟨t,orig,sep,?_,weave⟩
  intro order ho
  obtain ⟨u,src,eq⟩ := perm order ho
  have same := stored_eq h (u := u) (n := n) eq
  exact ⟨u,raisePub src,eq,same,by unfold Replay.snapshot; rw [same]⟩

private theorem grid (tr : ExpLUTReplayTransport) (b : Replay.Batch) (h : Heap)
    (p : Policy) (m n : Memory) (nd : b.order.Nodup) (cover : Covered b h p m)
    (pub : Replay.Published b h b.order m n) : Result b h p m n :=
  gridSource tr b h p m n nd (lower cover pub [] rfl (.nil _))

private theorem supported (b : Replay.Batch) (h : Heap) (p : Policy) (t : Trace)
    {is x y} (pub : Published (Transfer.batch (machine b h p) t) is x y)
    (q : Packet) (mem : q ∈ serial (Transfer.batch (machine b h p) t) is) :
    plain q.op := by
  induction pub with
  | wait => simp [serial] at mem
  | next _ cert _ ih =>
    rw [serial,List.flatMap_cons,List.mem_append] at mem
    rcases mem with head|tail
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp head
      obtain ⟨s,hs,hs'⟩ := List.mem_flatMap.mp he
      exact cert.1.1.1 s hs e hs'
    · exact ih tail

private theorem eventFold (init : Lachesis.Front.Loc → Lachesis.Val)
    (xs : List Packet) (ok : ∀ q ∈ xs, plain q.op) (m : Memory) :
    ((xs.map fun q => encode q.op).foldlM (Replay.event init) m).map rep =
      ExpLUTReplay.run (initial init) xs (rep m) := by
  induction xs generalizing m with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons,List.foldlM_cons,ExpLUTReplay.run]
    have sim := eventMap ExpLUT.replay_transport.1 init q.op (ok q List.mem_cons_self) m
    unfold event at sim
    cases one : Replay.event init m (encode q.op) with
    | none =>
      rw [one] at sim
      split <;> simp_all
    | some u =>
      rw [one] at sim
      split
      next enabled =>
        rw [ite_eq_left enabled] at sim
        have next : rep u = q.op.put (rep m) := Option.some.inj sim
        rw [← next]
        exact ih (fun p hp => ok p (List.mem_cons_of_mem _ hp)) u
      next disabled =>
        rw [ite_eq_right disabled] at sim
        contradiction

/-- A lane-order preserving weave of the certified records can be replayed
as real whole Lachesis memory events. No additional byte choices occur.
This is a synchronized record model, without a PTX scheduling claim. -/
def ConcreteWeaves (b : Replay.Batch) (h : Heap) (policy : Policy) (m n : Memory) :=
  ∃ t : Trace,
    let a := Transfer.batch (machine b h policy) t
    Published a b.order (rep m) (rep n) ∧ Separated (serial a b.order) ∧
    ∀ ys, Weave (serial a b.order) ys → ∀ x : Memory, rep x = rep m →
      ∃ y : Memory,
        (ys.map fun q => encode q.op).foldlM (Replay.event (b.init h)) x = some y ∧
        rep (Replay.heapOnly y) = rep n ∧
        Replay.stored h (Replay.heapOnly y) = Replay.stored h n ∧
        Replay.snapshot h (Replay.heapOnly y) = Replay.snapshot h n

private theorem appendSteps {p s xs ys x y z} (a : Dense.Steps p s xs x y)
    (b : Dense.Steps p s ys y z) : Dense.Steps p s (xs ++ ys) x z := by
  induction a with
  | nil => exact b
  | cpu ok _ ih => exact .cpu ok (ih b)
  | gpu pkt legal pub _ ih => exact .gpu pkt legal pub (ih b)

private theorem path (tr : ExpLUTReplayTransport) {p s js m n}
    (steps : Dense.Steps p s js m n) (cover : PrefixCoverage p s) :
    ∀ pre, Dense.beforeDecode s = pre ++ js → Dense.Steps p s pre {} m →
      SafeSteps p s js m n := by
  induction steps with
  | nil => exact fun _ _ _ => .nil _
  | @cpu st op tail x y z host _ ih =>
    intro pre order first
    exact .cpu host (ih (pre ++ [(st,.host op)]) (by simpa using order)
      (appendSteps first (.cpu host (.nil _))))
  | @gpu st op count tail x y z k ws pkt legal pub _ ih =>
    intro pre order first
    obtain ⟨base,r,alloc,hc⟩ := cover st op count x ⟨pre,tail,order,first⟩ k ws pkt
    have nd : (Dense.batch p k ws count).order.Nodup := List.nodup_range
    exact .gpu pkt legal pub ⟨_,grid tr _ _ _ x y nd hc pub⟩
      (ih (pre ++ [(st,.grid op count)]) (by simpa using order)
        (appendSteps first (.gpu pkt legal pub (.nil _))))

end LachesisReplayLink

namespace ExpLUT

theorem replay_bridge : ExpLUTLachesisLink := by
  have tr := replay_transport
  refine ⟨grid tr,?_,?_⟩
  · intro p s n ran cover
    exact path tr (dense_prefix ran).1 cover [] rfl (.nil _)
  · intro b h m n order cover ran
    exact grid tr b h single m n (by rw [order]; exact List.nodup_range) cover (replay_publish ran)

#print axioms replay_bridge

theorem replay_of_source {b : Replay.Batch} {h p m n} (nd : b.order.Nodup)
    (src : ExpLUTReplay.Transfer.Source (machine b h p) b.order m n) :
    Result b h p m n := gridSource replay_transport b h p m n nd src

#print axioms replay_of_source

theorem replay_observe (h : Heap) {x y : Memory} (eq : rep x = rep y) :
    Replay.stored h x = Replay.stored h y ∧ Replay.snapshot h x = Replay.snapshot h y := by
  have same := stored_eq h eq
  exact ⟨same,by unfold Replay.snapshot; rw [same]⟩

theorem replay_rebase {b h p m n} (res : Result b h p m n)
    {order : List Nat} (perm : b.order.Perm order) {x : Memory} (eq : rep x = rep m) :
    ∃ y, Replay.Published b h order x y ∧ rep y = rep n := by
  obtain ⟨t,pub,sep,_⟩ := res
  have reorder := (replay_separation.2.2.2.1 _ _ _
    (order,ExpLUTReplay.serial (ExpLUTReplay.Transfer.batch (machine b h p) t) b.order) pub
    ⟨sep,perm,fun _ => rfl⟩).1
  obtain ⟨u,src,hu⟩ := replay_recover (laws replay_transport b h p) t reorder x eq
  exact ⟨u,raisePub src,hu⟩

#print axioms replay_observe
#print axioms replay_rebase

open ExpLUTReplay

theorem replay_interleaving {b h p m n} (res : Result b h p m n) :
    ConcreteWeaves b h p m n := by
  obtain ⟨t,orig,sep,_,woven⟩ := res
  refine ⟨t,orig,sep,?_⟩
  intro ys weave x eq
  have ok : ∀ q ∈ ys, plain q.op := by
    intro q hq
    have member : q ∈ view q.lane ys := List.mem_filter.mpr ⟨hq,by simp⟩
    rw [← weave q.lane] at member
    exact supported b h p t orig q (List.mem_filter.mp member).1
  have same := eventFold (b.init h) ys ok x
  rw [eq] at same
  have goal := (woven ys weave).2.2
  change (ExpLUTReplay.run (initial (b.init h)) ys (rep m)).map heapOnly = some (rep n) at goal
  rw [← same] at goal
  cases run : (ys.map fun q => encode q.op).foldlM (Replay.event (b.init h)) x with
  | none => simp [run] at goal
  | some y =>
    have hw : rep (Replay.heapOnly y) = heapOnly (rep y) :=
      (laws replay_transport b h p).wait y
    have endEq : rep (Replay.heapOnly y) = rep n := by rw [hw]; simpa [run] using goal
    exact ⟨y,rfl,endEq,replay_observe h endEq⟩

#print axioms replay_interleaving
end ExpLUT
