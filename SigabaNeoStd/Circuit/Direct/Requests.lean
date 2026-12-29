import SigabaNeoStd.Circuit.Direct.Ports
import SigabaNeoStd.Circuit.Direct.Arithmetic

/-! Direct wiring of query and sample requests. The channel, event tag and
payload delimiter are fixed at circuit construction time. -/
namespace SigabaNeo.Circuit.Direct
open Block Ops
set_option autoImplicit false
variable {ops : Nat}

def draw (n : Nat) : Driver where
  width _ := n.log2 + 2
  logic _ := constant (4*n+1)

theorem draw_emits (n : Nat) (h : List (List Bool)) :
    (draw n).Emits h (.inr (.inl n) : Event ops) := by
  constructor
  · change 4*n+1 < 2^(n.log2+2+1)
    have b : n < 2^(n.log2+1) := Nat.lt_log2_self
    rw [show n.log2+2+1 = (n.log2+1)+2 from rfl, Nat.pow_add]
    omega
  · exact fun _ _ => rfl

theorem draw_gates (n m : Nat) : ((draw n).controller (ops := ops)).gates m = 0 :=
  Driver.gates _ _

def request (ch : Fin ops) (w : Nat) (b : Nat → Block) : Driver where
  width _ := 2+(ops.log2+1)+w
  logic n := seq (b n) (wires (append 2 (literal 2)
    (append (ops.log2+1) (literal ch.val) fun j =>
      if j = w then .lit true else .input j)))

theorem request_gates (ch : Fin ops) (w : Nat) (b : Nat → Block) (n : Nat) :
    ((request ch w b).controller (ops := ops)).gates n = (b n).work :=
  Driver.gates _ _

theorem request_emits (ch : Fin ops) (w : Nat) (b : Nat → Block)
    (h : List (List Bool)) (x : List Bool) (len : x.length = w)
    (correct : ∀ i < w, (b (encodeTuple h).length).run (fun j => (encodeTuple h).getD j false) i =
      x.getD i false) :
    (request ch w b).Emits h (.inr (.inr (ch,x))) := by
  let c := ops.log2+1
  have hc : ch.val < 2^c := Nat.lt_trans ch.isLt Nat.lt_log2_self
  constructor
  · have hx := (wordCode_bounds x).2
    rw [len] at hx
    have he := Nat.mul_le_mul_left (2^c) hx
    rw [Nat.mul_succ] at he
    change 4*(ch.val + 2^c * wordCode x) + 2 < 2^(2+c+w+1)
    rw [show 2+c+w+1 = 2+(c+(w+1)) by omega, Nat.pow_add 2 2 (c+(w+1)), Nat.pow_add 2 c (w+1)]
    omega
  intro i hi
  change i < 2+c+w+1 at hi
  change _ = (2^2 * (ch.val + 2^c * wordCode x) + 2).testBit i
  rw [Nat.testBit_two_pow_mul_add _ (by decide : 2 < 2^2),Nat.add_comm ch.val,
      Nat.testBit_two_pow_mul_add _ hc,wordCode_bit,len]
  let y := (b (encodeTuple h).length).run (fun j => (encodeTuple h).getD j false)
  change Pin.read y (append 2 (literal 2) (append c (literal ch.val) fun j =>
      if j = w then .lit true else .input j) i) = _
  by_cases hi₀ : i < 2
  · simp [append,hi₀,literal,Pin.read]
  by_cases hi₁ : i-2 < c
  · simp [append,hi₀,hi₁,literal,Pin.read]
  by_cases hi₂ : i-2-c = w
  · simp [append,hi₀,hi₁,hi₂,Pin.read]
  · simp only [append,hi₀,hi₁,hi₂,↓reduceIte,Pin.read]
    exact correct _ (by omega)

theorem frame_tag (x : List Bool) (j : Nat) (hj : j ≤ x.length) :
    (frameBits x).getD (2*j) false = decide (j < x.length) := by
  induction x generalizing j with
  | nil => have : j = 0 := by simpa using hj
           subst j
           rfl
  | cons b bs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [Nat.mul_succ]
      change (frameBits bs).getD (2*j) false = _
      simpa using ih j (by simpa using hj)

/-- Search only for the first delimiter. The reverse fold overwrites any
spurious matches in the payload of the second frame. -/
def replyPrefix (n w : Nat) : Block :=
  fold (n/2) w (constant 0)
    (fun t => let j := n/2-1-t
              append 1 (pins (2*j)) fun i => .input (2*j+2+2*i))
    (via (append 1 (pins w) (append w (pins 0) (pins (w+1)))) (mux w))

theorem replyPrefix_work (n w : Nat) :
    (replyPrefix n w).work = n/2 * (w * 4) := by
  simp [replyPrefix,work,schedule,Fixed.Schedule.count,via,mux,choose,gate,inv,wire,constant]

theorem replyPrefix_bit (x y : List Bool) (w i : Nat) (hi : i < w) :
    (replyPrefix (encodeTuple [x,y]).length w).run
      (fun j => (encodeTuple [x,y]).getD j false) i = y.getD i false := by
  let xs := encodeTuple [x,y]
  let m := xs.length/2
  have hm : m = x.length+y.length+1 := by
    simp [m,xs,encodeTuple_cons,encodeTuple_nil]
    omega
  let input := fun j => xs.getD j false
  let route := fun (t : Nat) => let j := m-1-t
                                append 1 (pins (2*j)) (fun k => .input (2*j+2+2*k))
  let r := append 1 (pins w) (append w (pins 0) (pins (w+1)))
  let body := via r (mux w)
  let step := fun (s : Signals) (t : Nat) =>
    body.evaluate (append w s.read (Pin.read input ∘ route t))
  let acc := fun t => (List.range t).foldl step ((constant 0).evaluate input)
  have eq (t : Nat) :
      (acc (t+1)).read i = if input (2*(m-1-t)) then (acc t).read i
        else input (2*(m-1-t)+2+2*i) := by
    have he : acc (t+1) = step (acc t) t := by simp [acc,List.range_succ,List.foldl_append]
    rw [he]
    let z := append w (acc t).read (Pin.read input ∘ route t)
    change (mux w).run (Pin.read z ∘ r) i = _
    rw [mux_bit _ _ hi]
    simp [z,r,route,append,pins,Pin.read,hi,show ¬ 1+i < 1 by omega,
      show ¬ 1+w+i < 1 by omega,show ¬ w+i<w by omega,
      show ¬ w+1+i<w by omega,show 1+w+i-1=w+i by omega,show w+1+i-w=1+i by omega]
  have flag (j : Nat) (hj : j ≤ x.length) : input (2*j) = decide (j < x.length) := by
    rw [← frame_tag _ _ hj]
    simp [input,xs,encodeTuple_cons,List.getD,List.getElem?_append_left
      (show 2*j < (frameBits x).length by simp;omega)]
  have out : input (2*x.length+2+2*i) = y.getD i false := by
    rw [← frame_get y i]
    change (encodeTuple (x :: [y])).getD _ false = _
    rw [encodeTuple_cons,List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp;omega),
        length_frameBits,show 2*x.length+2+2*i-(2*x.length+1) = 2*i+1 by omega]
    rfl
  have inv (t : Nat) (ha : y.length < t) (hb : t ≤ m) : (acc t).read i = y.getD i false := by
    induction t with
    | zero => omega
    | succ t ih =>
      rw [eq,flag _ (by omega)]
      by_cases h : t = y.length
      · rw [show m-1-t = x.length by omega]
        simpa using out
      · rw [decide_eq_true (by omega : m-1-t < x.length),ite_eq_left rfl]
        exact ih (by omega) (by omega)
  exact inv m (by omega) (by omega)

/-- At the first call the framed length is odd. With one reply it is even,
regardless of either word's length. Specializing on that public parity
requires no selector gates. -/
def once (a z : Driver) : Driver where
  width n := (if n%2 = 1 then a else z).width n
  logic n := (if n%2 = 1 then a else z).logic n

theorem once_executes (a z : Driver) (x : List Bool) (q : Query ops)
    (f : Answer ops q → List Bool)
    (start : a.Emits [x] (.inr q))
    (stop : ∀ y, (z.controller (ops := ops)).Executes [x,reply q y] (.pure (f y))) :
    (once a z).controller.Executes [x] (.liftBind q (fun y => .pure (f y))) := by
  apply Driver.ask
  · have h : (encodeTuple [x]).length%2 = 1 := by simp [encodeTuple_cons,encodeTuple_nil]
    simpa only [Driver.Emits,once,h,↓reduceIte] using start
  · intro y
    apply Controller.Executes.done
    have h : (encodeTuple [x,reply q y]).length%2 ≠ 1 := by
      simp [encodeTuple_cons,encodeTuple_nil]
      omega
    cases stop y with
    | done hread =>
      have he : ((once a z).controller (ops := ops)).read [x,reply q y] =
          (z.controller (ops := ops)).read [x,reply q y] := by
        have eq := congrArg (fun d : Driver => (d.controller (ops := ops)).read [x,reply q y])
          (show (if (encodeTuple [x,reply q y]).length%2 = 1 then a else z) = z from ite_eq_right h)
        exact eq
      exact he.trans hread

def receive (w : Nat) := terminal w fun n => replyPrefix n w

theorem receive_correct (w : Nat) (x y : List Bool) :
    ((receive w).controller (ops := ops)).Executes [x,y] (.pure (padWord w y)) := by
  apply terminal_done _ _ _ _ (pad_length _ _)
  intro i hi
  rw [replyPrefix_bit x y w i hi]
  by_cases h : i < y.length
  · simp [padWord,List.getD,h,hi]
  · simp [padWord,List.getD,List.getElem?_append_right (show (y.take w).length ≤ i by simp;omega),
      List.getElem?_replicate,List.getElem?_eq_none (show y.length ≤ i by omega)]
    split <;> rfl

/-- A complete one-call protocol. The query payload can depend on the
input through any certified block. Every reply, including an empty or
overlong word, is handled by the same family of circuits. -/
theorem query_return (ch : Fin ops) (w v : Nat) (b : Nat → Block) (x arg : List Bool)
    (len : arg.length = w)
    (correct : ∀ i < w, (b (encodeTuple [x]).length).run (fun j => (encodeTuple [x]).getD j false) i =
      arg.getD i false) :
    (once (request ch w b) (receive v)).controller.Executes [x]
      (.liftBind (.inr (ch,arg) : Query ops) (fun y => .pure (padWord v y))) :=
  once_executes _ _ _ _ _ (request_emits ch w b [x] arg len correct)
    (fun y => receive_correct v x y)

theorem draw_return (n : Nat) (x : List Bool) :
    ((once (draw n) (receive (n.log2+1))).controller (ops := ops)).Executes [x]
      (.liftBind (.inl n : Query ops) (fun i => .pure (reply (.inl n : Query ops) i))) := by
  refine once_executes _ _ _ _ _ (draw_emits n [x]) ?_
  intro i
  have h : (reply (.inl n : Query ops) i).length = n.log2+1 := by simp [reply,Fixed.word]
  simpa [padWord,h,List.take_of_length_le (le_of_eq h)] using (receive_correct (ops := ops) (n.log2+1) x (reply (.inl n : Query ops) i))

end SigabaNeo.Circuit.Direct
