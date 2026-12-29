import SigabaNeoStd.Circuit.Direct.Compiler.Cursor

/-! A call validates the actual input wires before requesting coins.
An accepted call stores the outputs of one shared copy of the kernel. -/
namespace SigabaNeo.Circuit.Direct.Compiler
open Cslib Block
set_option autoImplicit false
variable {ops : Nat}

structure Location where
  g : Implementation
  k : Nat
  env : Sizes

abbrev Builder := Cont → Cont

def Realizes (build : Builder) (f : Store → Exec ops Store) : Prop :=
  ∀ (cont : Cont) (next : Store → Process ops), Agrees cont next →
    Agrees (build cont) (fun s => finish (f s) next)

def validate (kernel : Kernel) (d : Component) (args : List Nat) (xs : List Row) : Block :=
  via (loadRoute (d.env args) d.inputs xs (literal 0)) (kernel.valid.getD (constant 1))

def produce (kernel : Kernel) (d : Component) (args : List Nat) (xs : List Row) (c : Cursor) :=
  via (loadRoute (d.env args) d.inputs xs (c.take (d.randAt args))) kernel.data

def storeResult (l : Location) (d : Component) (args : List Nat) (outs : List Ref)
    (cont : Cont) (c : Cursor) (s : Heap) (b : Block) : Packet :=
  let e := d.env args
  let w := span e d.outputs
  let k := cont ((c.skip (d.randAt args)).shift w)
  let rest := Heap.save l.g l.k l.env (s.shift w) (outs.zip (rows e 0 d.outputs)) k
  rest.feed (pair w b (wire 0))

def applyKernel (l : Location) (kernel : Kernel) (d : Component) (args : List Nat)
    (outs : List Ref) (cont : Cont) (c : Cursor) (s : Heap) (xs : List Row) : Packet :=
  let out := storeResult l d args outs cont c s (produce kernel d args xs c)
  let wait := c.wait (d.randAt args) out
  let accept := wait.check (validate kernel d args xs) false
  accept.check (checks (d.env args) d.inputs xs) false

def call (l : Location) (d : Component) (args : List Nat) (ins outs : List Ref) : Builder :=
  fun cont c s =>
    if ins.length = d.inputs.length ∧ outs.length = d.outputs.length then
      match library d.name args, fetch s l.k l.env (d.env args) (d.inputs.zip ins) with
      | some kernel, some xs => applyKernel l kernel d args outs cont c s xs
      | _, _ => .reject
    else .reject

variable {kernel : Kernel} {d : Component} {args : List Nat} {xs : List Row}

theorem validate_ok (h : kernel.Correct d args) (hs : Sized (d.env args) d.inputs xs)
    (x : Bus) (hx : d.Shaped args d.inputs (reads xs x)) :
    (validate kernel d args xs).run x 0 = d.require args (reads xs x) := by
  have hz : Pin.read x ∘ literal 0 = stream [] := by funext j; simp [literal,stream,List.getD,Pin.read]
  rw [validate,via_run,route_ok hs x hz]
  have he := h (reads xs x) (List.replicate (d.randAt args) false) hx (by simp)
  have hb := congrArg Option.isSome he
  simp only [Kernel.eval] at hb
  cases hv : kernel.valid with
  | none => simpa [hv,constant_run] using hb
  | some b =>
    simp only [hv,Option.all_some,Option.getD_some] at hb ⊢
    split at hb <;> split at hb <;> simp_all

theorem produce_ok (h : kernel.Correct d args) (hs : Sized (d.env args) d.inputs xs)
    (x : Bus) (hx : d.Shaped args d.inputs (reads xs x))
    (ok : d.require args (reads xs x) = true)
    (c : Cursor) (rs : Replies) (hc : c.Live x rs)
    (enough : d.randAt args ≤ rs.length) :
    outputs (d.env args) ((produce kernel d args xs c).run x) 0 d.outputs =
      d.meaning args (reads xs x) ((rs.take (d.randAt args)).map coinValue) := by
  rw [produce,via_run,route_ok hs x (hc.take _ enough)]
  have he := h _ _ hx (by rw [List.length_map,List.length_take_of_le enough] :
    ((rs.take (d.randAt args)).map coinValue).length = d.randAt args)
  rw [Kernel.eval,ite_eq_left ok] at he
  split at he <;> simp_all only [Option.some.injEq,reduceCtorEq]

theorem storeResult_ok (l : Location) (d : Component) (args : List Nat) (outs : List Ref)
    (ho : outs.length = d.outputs.length) (cont : Cont) (next : Store → Process ops)
    (h : Agrees cont next) (c : Cursor) (s : Heap) (b : Block) (x : Bus) (rs : Replies)
    (hc : c.Live x rs) (enough : d.randAt args ≤ rs.length) :
    let ys := outputs (d.env args) (b.run x) 0 d.outputs
    (storeResult l d args outs cont c s b).Realizes x (rs.drop (d.randAt args))
      (finish (do
        guardM (ys.length = outs.length)
        (outs.zip ys).foldlM (fun m (r,y) => writeRef l.g l.k m l.env r y) (s.read x)) next) := by
  let e := d.env args
  let w := span e d.outputs
  let v := append w (b.run x) x
  let ds := rows e 0 d.outputs
  have hrows : reads ds v = outputs e (b.run x) 0 d.outputs :=
    rows_ok e _ _ _ _ _ (by simp [w])
  have ht : (reads ds v).length = outs.length := by simp [reads,ds,ho]
  have hm := Heap.save_ok l.g l.k l.env (s.shift w) (outs.zip ds)
    (cont ((c.skip (d.randAt args)).shift w)) v (rs.drop (d.randAt args)) next
    (fun s' => h _ s' _ _ ((hc.skip _ enough).shift w _))
  dsimp only
  rw [← hrows,guardM,decide_eq_true ht,ite_eq_left rfl,pure_bind,reads,List.zip_map_right,List.foldlM_map]
  apply Packet.feed_ok
  rw [pair_run,wire_id]
  unfold v at hm
  rw [Heap.read_shift] at hm
  exact hm

noncomputable def runKernel (l : Location) (d : Component) (args : List Nat)
    (outs : List Ref) (s : Store) (xs : List (List Nat)) : Exec ops Store := do
  guardM (within (d.env args) d.inputs xs)
  guardM (d.require args xs)
  let ys := d.meaning args xs (← (Program.handler (ops := ops)).coins (d.randAt args))
  guardM (ys.length = outs.length)
  (outs.zip ys).foldlM (fun m (r,y) => writeRef l.g l.k m l.env r y) s

theorem applyKernel_ok (l : Location) (h : kernel.Correct d args) (hs : Sized (d.env args) d.inputs xs)
    (outs : List Ref) (ho : outs.length = d.outputs.length)
    (cont : Cont) (next : Store → Process ops) (hk : Agrees cont next)
    (c : Cursor) (s : Heap) (x : Bus) (rs : Replies) (hc : c.Live x rs) :
    (applyKernel l kernel d args outs cont c s xs).Realizes x rs
      (finish (runKernel l d args outs (s.read x) (reads xs x)) next) := by
  unfold applyKernel runKernel
  dsimp only
  cases hb : within (d.env args) d.inputs (reads xs x) with
  | false =>
    simp only [guardM,Bool.false_eq_true,↓reduceIte,failure_bind,finish_failure]
    exact .done (Packet.stopped _ false ((checks_ok _ _ _ _).trans hb))
  | true =>
    apply Packet.proceed false ((checks_ok _ _ _ _).trans hb)
    have hx := shaped hs hb
    have hv := validate_ok h hs x hx
    cases ht : d.require args (reads xs x) with
    | false =>
      simp only [guardM,Bool.false_eq_true,↓reduceIte,pure_bind,failure_bind,finish_failure]
      exact .done (Packet.stopped _ false (hv.trans ht))
    | true =>
      apply Packet.proceed false (hv.trans ht)
      simp only [guardM,↓reduceIte,pure_bind,Program.handler]
      rw [finish_bind,finish_lift]
      apply hc.sample
      intro he
      rw [← produce_ok h hs x hx ht c rs hc he]
      exact storeResult_ok l d args outs ho cont next hk c s _ x rs hc he

theorem call_ok (l : Location) (op : Op) (ps : List Size) (ins outs : List Ref)
    (h : Certified op.component (ps.map (·.eval l.k l.env))) :
    Realizes (ops := ops) (call l op.component (ps.map (·.eval l.k l.env)) ins outs)
      ((Node.call op ps ins outs).run l.g l.k Program.handler l.env) := by
  obtain ⟨kernel,hl,hk⟩ := h
  intro cont next he c s x rs hc
  dsimp only
  by_cases ha : ins.length = op.component.inputs.length ∧ outs.length = op.component.outputs.length
  · rw [Node.run]
    dsimp only
    simp only [call,hl,guardM,ite_eq_left ha,decide_eq_true ha,↓reduceIte,pure_bind]
    rw [fetch_ok]
    cases hg : fetch s l.k l.env (op.component.env (ps.map (·.eval l.k l.env))) (op.component.inputs.zip ins) with
    | none =>
      simp only [Option.map_none,fromOption,failure_bind,finish_failure]
      exact Packet.reject_ok _ _
    | some xs =>
      simp only [Option.map_some,fromOption,pure_bind]
      exact applyKernel_ok l hk (fetch_size ha.1 hg) outs ha.2 cont next he c s x rs hc
  · simp only [call,Node.run,guardM,ha,decide_false,Bool.false_eq_true,↓reduceIte,
      failure_bind,finish_failure]
    exact Packet.reject_ok _ _

end SigabaNeo.Circuit.Direct.Compiler
