import SigabaNeoStd.Circuit.Direct.Compiler.Call

/-! Public copies are pure routing. A secret choice uses a multiplexer
and propagates the validity of the selected reference only. -/
namespace SigabaNeo.Circuit.Direct.Compiler
open Block
set_option autoImplicit false
variable {ops : Nat}

def copy (l : Location) (dst src : Ref) (n : Nat) : Builder := fun cont c s =>
  match s.load l.k l.env src n with
  | none => .reject
  | some a => Heap.write l.g l.k l.env s dst a (cont c)

theorem copy_ok (l : Location) (dst src : Ref) (n : Size) :
    Realizes (ops := ops) (copy l dst src (n.eval l.k l.env))
      ((Node.copy dst src n).run l.g l.k Program.handler l.env) := by
  intro cont next h c s x rs hc
  dsimp only [copy]
  rw [Node.run,Heap.load_ok]
  cases s.load l.k l.env src (n.eval l.k l.env) with
  | none =>
    simp only [Option.map_none,fromOption,failure_bind,finish_failure]
    exact Packet.reject_ok _ _
  | some a =>
    simp only [Option.map_some,fromOption,pure_bind]
    exact Heap.write_ok _ _ _ _ _ _ _ _ _ _ (fun s' => h c s' x rs hc)

private def width (a : Option Row) := (a.map Row.width).getD 0

private def lane : Option Row → Route
  | none => literal 0
  | some a => append 1 (literal 1) (a.atBit 0)

private def condition (r : Row) :=
  if r.width = 1 then wires (r.source 0) else via (r.source 0) (any r.width)

private theorem condition_bit (r : Row) (x : Bus) (hr : r.size = 1) :
    (condition r).run x 0 = decide ((r.read x).headD 0 ≠ 0) := by
  rw [List.headD_eq_getD,r.get x (by omega)]
  have hv := any_bit (Pin.read x ∘ r.source 0) (r.word_lt x 0)
    (fun i hi => (bits_at _ hi).symm)
  rw [condition,← hv]
  split
  · rename_i h
    rw [h,wires_run]
    apply Bool.eq_iff_iff.mpr
    rw [any_iff]
    simp
  · rfl

private def chooseRow (w : Nat) (r : Row) (a b : Option Row) :=
  seq (pair 1 (condition r) (wires (append (1+w) (lane a) (lane b)))) (mux (1+w))

private theorem choose_at (w : Nat) (r : Row) (a b : Option Row)
    (x : Bus) (hr : r.size = 1) (i : Nat) (hi : i < 1+w) :
    (chooseRow w r a b).run x i =
      Pin.read x (lane (if (r.read x).headD 0 ≠ 0 then a else b) i) := by
  rw [chooseRow,seq_run,pair_run,mux_bit _ _ hi,append_left (by decide : 0 < 1),
    condition_bit r x hr,Nat.add_assoc,append_right,append_right,wires_run]
  simp only [Function.comp_apply,append_left hi,append_right,decide_eq_true_eq]
  split <;> rfl

private def chosen (w : Nat) : Row := ⟨1,w,fun _ => pins 1⟩

private def selectFrom (l : Location) (dst : Ref) (s : Heap) (r : Row) (a b : Option Row)
    (cont : Cont) (c : Cursor) : Packet :=
  let w := max (width a) (width b)
  let next := Heap.write l.g l.k l.env (s.shift (1+w)) dst (chosen w) (cont (c.shift (1+w)))
  (next.check (wire 0) false).feed (pair (1+w) (chooseRow w r a b) (wire 0))

private theorem selectFrom_ok (l : Location) (dst : Ref) (s : Heap) (r : Row)
    (a b : Option Row) (hr : r.size = 1)
    (ha : ∀ y, a = some y → y.size = 1) (hb : ∀ y, b = some y → y.size = 1)
    (cont : Cont) (next : Store → Process ops) (h : Agrees cont next)
    (c : Cursor) (x : Bus) (rs : Replies) (hc : c.Live x rs) :
    let y := if (r.read x).headD 0 ≠ 0 then a else b
    (selectFrom l dst s r a b cont c).Realizes x rs (finish
      (fromOption (y.map (fun z => z.read x)) >>= writeRef l.g l.k (s.read x) l.env dst) next) := by
  let w := max (width a) (width b)
  let y := if (r.read x).headD 0 ≠ 0 then a else b
  let z := (chooseRow w r a b).run x
  let t := append (1+w) z x
  have e (i : Nat) (hi : i < 1+w) : t i = Pin.read x (lane y i) :=
    (append_left hi).trans (choose_at w r a b x hr i hi)
  have hw : width y ≤ w := by unfold y w; split <;> simp
  have hs : ∀ d, y = some d → d.size = 1 := by unfold y; split <;> assumption
  dsimp only
  apply Packet.feed_ok
  rw [pair_run,wire_id]
  change Packet.Realizes _ t _ (finish (fromOption (y.map (fun z => z.read x)) >>= _) next)
  cases hy : y with
  | none =>
    simp only [Option.map_none,fromOption,failure_bind,finish_failure]
    have h0 := e 0 (by omega)
    rw [hy] at h0
    exact .done (Packet.stopped _ false (by rw [wire_id];exact h0))
  | some d =>
    have hd := hs d hy
    rw [hy] at hw
    change d.width ≤ w at hw
    have hx : (chosen w).read t = d.read x := by
      apply Row.ext_read (by rw [Row.length,hd];rfl)
      intro j hj
      have hj0 : j = 0 := by change j < 1 at hj;omega
      subst j
      rw [d.get x (by omega)]
      apply bits_nat (Nat.lt_of_lt_of_le (d.word_lt x 0) (Nat.pow_le_pow_right (by decide) hw))
      intro i hi
      change t (1+i) = _
      rw [e _ (by omega),hy,lane,append_right,d.bit]
    have h0 := e 0 (by omega)
    rw [hy] at h0
    simp only [Option.map_some,fromOption,pure_bind]
    apply Packet.proceed false (by rw [wire_id];exact h0)
    have ht := Heap.write_ok l.g l.k l.env (s.shift (1+w)) dst (chosen w)
      (cont (c.shift (1+w))) t rs next (fun s' => h _ s' _ _ (hc.shift _ z))
    rw [hx,show (s.shift (1+w)).read t = s.read x from Heap.read_shift _ _ _ _] at ht
    exact ht

def select (l : Location) (dst cond a b : Ref) : Builder := fun cont c s =>
  let get := fun r => s.load l.k l.env r 1
  match get cond with
  | none => .reject
  | some r => selectFrom l dst s r (get a) (get b) cont c

theorem select_ok (l : Location) (dst cond a b : Ref) :
    Realizes (ops := ops) (select l dst cond a b)
      ((Node.select dst cond a b).run l.g l.k Program.handler l.env) := by
  intro cont next h c s x rs hc
  dsimp only [select]
  rw [Node.run,Heap.load_ok]
  cases hr : s.load l.k l.env cond 1 with
  | none =>
    simp only [Option.map_none,fromOption,failure_bind,finish_failure]
    exact Packet.reject_ok _ _
  | some r =>
    simp only [Option.map_some,fromOption,pure_bind,Heap.load_ok]
    have ht := selectFrom_ok l dst s r (s.load l.k l.env a 1) (s.load l.k l.env b 1)
      (Heap.load_size hr) (fun _ => Heap.load_size) (fun _ => Heap.load_size) cont next h c x rs hc
    have e : s.load l.k l.env (if (r.read x).headD 0 ≠ 0 then a else b) 1 =
        if (r.read x).headD 0 ≠ 0 then s.load l.k l.env a 1 else s.load l.k l.env b 1 := by
      split <;> rfl
    rw [e]
    exact ht

end SigabaNeo.Circuit.Direct.Compiler
