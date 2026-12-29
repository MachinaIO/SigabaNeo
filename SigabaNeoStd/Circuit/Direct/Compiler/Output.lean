import SigabaNeoStd.Circuit.Direct.Compiler.Nodes

/-! Output ports are big-endian within each element. With a length
port, compare each bit position against the clipped length and place
the high delimiter at precisely that position. -/
namespace SigabaNeo.Circuit.Direct.Compiler
open Block Ops
set_option autoImplicit false
variable {ops : Nat}

theorem limit_at {w l : Nat} (x : Bus) (a : l < 2^w)
    (h : ∀ i < w, x i = l.testBit i) (n i : Nat) (hi : i < w) :
    (limit w n).run x i = (min l n).testBit i := by
  rw [limit]
  split
  · rw [wire_id,h i hi,min_eq_left (by omega)]
  rw [seq_run,mux_bit _ _ hi,pair_run,pair_run,append_left (by decide : 0<1),
    before_bit _ a h,Nat.add_assoc,append_right,append_right,append_left hi,append_right,
    wire_id,constant_run,h _ hi]
  by_cases e : n < l
  · rw [decide_eq_true e,ite_eq_left rfl,min_eq_right (by omega)]
  · rw [decide_eq_false e,ite_eq_right (by decide),min_eq_left (by omega)]

def Row.serialize (r : Row) (w : Nat) : Route :=
  fun i => r.atBit (i/w) (w-1-i%w)

theorem Row.serialize_ok (r : Row) (w : Nat) (x : Bus) :
    ∀ i < r.size*w, Pin.read x (r.serialize w i) = stream (unchunk w (r.read x)) i := by
  apply by_word
  intro j hj i hi
  have d : (j*w+i)/w = j := by
    rw [Nat.mul_comm j w,Nat.mul_add_div (by omega : 0 < w),Nat.div_eq_of_lt hi,Nat.add_zero]
  have m : (j*w+i)%w = i := by rw [Nat.mul_comm j w,Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
  rw [serialize,d,m,bit,unchunk_read _ (by simpa using hj : j < (r.read x).length) hi,get _ _ hj]

def fixed (n : Nat) (src : Route) : Packet :=
  ⟨n,pair 2 (constant 0) (wires (append n src (literal 1)))⟩

theorem fixed_ok {bs : List Bool} (x : Bus) {n : Nat} {src : Route}
    (hl : bs.length = n) (h : ∀ j < n, Pin.read x (src j) = stream bs j) :
    (fixed n src).Encodes x (some bs) := by
  simp only [Packet.Encodes,fixed,pair_run,append_left (by decide : 0<2),
    constant_run,Nat.zero_testBit,Bool.false_eq_true,↓reduceIte]
  refine ⟨bs,rfl,hl.le,?_⟩
  intro i hi
  rw [append_right,wires_run,Function.comp_apply,wordCode_bit,hl]
  by_cases he : i=n
  · subst i
    simp [append,literal,Pin.read]
  · rw [append_left (by omega),ite_eq_right he]
    exact h i (by omega)

def dynamic (n : Nat) (src : Route) (len : Row) : Packet :=
  let w := max len.width (n.log2+1)
  let clip := via (len.atBit 0) (limit w n)
  let step := bor (Block.eq w) (band (lt w) (wire (2*w)))
  let route := fun i => append w (literal i) (append w (pins 0) (pins (w+i)))
  let data := seq (pair w clip (wires src)) (batch (n+1) 1 route step)
  ⟨n,pair 2 (constant 0) data⟩

theorem dynamic_ok {bs : List Bool} (x : Bus) {n : Nat} {src : Route} (len : Row)
    (hl : bs.length = n) (h : ∀ j < n, Pin.read x (src j) = stream bs j) :
    (dynamic n src len).Encodes x (some (bs.take (len.word x 0))) := by
  let w := max len.width (n.log2+1)
  let l := len.word x 0
  let clip := via (len.atBit 0) (limit w n)
  have hw : l < 2^w := Nat.lt_of_lt_of_le (len.word_lt x 0)
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hn : n < 2^w := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hc (i : Nat) (hi : i < w) : clip.run x i = (min l n).testBit i := by
    unfold clip
    rw [via_run]
    exact limit_at _ hw (fun j _ => len.bit _ _ j) _ _ hi
  change (Packet.mk n (pair 2 (constant 0) (seq (pair w clip (wires src)) _))).Encodes x
    (some (bs.take l))
  simp only [Packet.Encodes,pair_run,append_left (by decide : 0<2),
    constant_run,Nat.zero_testBit,Bool.false_eq_true,↓reduceIte]
  refine ⟨bs.take l,rfl,by simp [hl],?_⟩
  intro i hi
  let y := append w (clip.run x) ((wires src).run x)
  let z := Pin.read y ∘ append w (literal i) (append w (pins 0) (pins (w+i)))
  have a (j : Nat) (hj : j < w) : z j = i.testBit j := by
    simp only [z,Function.comp_apply,append_left hj,literal,Pin.read]
  have b (j : Nat) (hj : j < w) : z (w+j) = (min l n).testBit j := by
    simp only [z,Function.comp_apply,append_right,append_left hj,pins,Pin.read,Nat.zero_add,y,hc _ hj]
  have he : z (2*w) = Pin.read x (src i) := by
    rw [two_mul]
    simp only [z,Function.comp_apply,append_right]
    simp [append,pins,Pin.read,y,wires_run]
  have hai := Nat.lt_of_le_of_lt hi hn
  have hb : min l n < 2^w := by omega
  rw [append_right,seq_run,pair_run,batch_one _ _ _ (by omega),bor_bit,band_bit,
    eq_bit z hai hb a b,lt_bit z hai hb a b,wire_at]
  change (decide (i = min l n) || decide (i < min l n) && z (2*w)) = _
  rw [he,wordCode_bit,List.length_take,hl]
  by_cases hlt : i < min l n
  · simp [show i ≠ min l n by omega,hlt,h i (by omega)]
    change stream bs i = stream (bs.take l) i
    rw [stream_take,ite_eq_left (by omega)]
  · by_cases e : i = min l n
    · simp [e]
    · have z0 := stream_after (bs := bs.take l) (j := i) (by rw [List.length_take,hl];omega)
      simp [hlt,e]
      exact z0

def encodeOutputs : List (Row × Nat) → Packet
  | [] => .reject
  | (r,w) :: rest =>
    match rest with
    | (len,_) :: _ =>
      if len.size = 0 then fixed (r.size*w) (r.serialize w)
      else dynamic (r.size*w) (r.serialize w) len
    | [] => fixed (r.size*w) (r.serialize w)

theorem encodeOutputs_ok (x : Bus) (ys : List (Row × Nat)) :
    (encodeOutputs ys).Encodes x (some (Program.wordOf (ys.map fun (a,w) => (a.read x,w)))) := by
  cases ys with
  | nil => exact (by simp [Packet.Encodes,encodeOutputs,Packet.reject,constant_run,
      Program.wordOf,show Nat.testBit 1 1 = false by decide])
  | cons rw ys =>
    rcases rw with ⟨r,w⟩
    have hl : (unchunk w (r.read x)).length = r.size*w := by simp
    cases ys with
    | nil => exact fixed_ok x hl (r.serialize_ok w x)
    | cons p ps =>
      rcases p with ⟨len,v⟩
      simp only [encodeOutputs,List.map_cons,Program.wordOf]
      by_cases h : len.size = 0
      · rw [ite_eq_left h,show len.read x = [] from List.eq_nil_of_length_eq_zero (by simpa)]
        exact fixed_ok x hl (r.serialize_ok w x)
      · have e : len.read x = len.word x 0 :: (len.read x).drop 1 := by
          rw [← len.get x (by omega : 0 < len.size),List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp;omega),Option.getD_some]
          exact List.drop_eq_getElem_cons (by simp;omega : 0 < (len.read x).length)
        rw [ite_eq_right h,e]
        exact dynamic_ok x len hl (r.serialize_ok w x)

theorem exports_ok (s : Heap) (x : Bus) (names : List String) :
    names.mapM (Store.get (m := Exec ops) (s.read x)) =
      fromOption ((names.mapM (fun name => s.lookup name)).map fun ys => ys.map (fun a => (a.read x).toArray)) := by
  induction names with
  | nil => simp [fromOption]
  | cons n ns ih =>
    rw [List.mapM_cons,ih,List.mapM_cons]
    simp only [Store.get,Heap.lookup_read]
    cases s.lookup n <;> cases ns.mapM (fun name => s.lookup name) <;> simp [fromOption]

def exitPort (names : List String) (widths : List Nat) : Cont := fun _ s =>
  match names.mapM (fun name => s.lookup name) with
  | none => .reject
  | some ys => encodeOutputs (ys.zip widths)

def answer (widths : List Nat) (ys : List (Array Nat)) : Process ops :=
  .pure (Program.wordOf ((ys.map Array.toList).zip widths))

theorem exitPort_ok (names : List String) (widths : List Nat) :
    Agrees (ops := ops) (exitPort names widths)
      (fun s => finish (names.mapM (Store.get s)) (answer widths)) := by
  intro _ s x rs _
  dsimp only [exitPort]
  rw [exports_ok]
  cases names.mapM (fun name => s.lookup name) with
  | none =>
    simp only [Option.map_none,fromOption,finish_failure]
    exact Packet.reject_ok _ _
  | some ys =>
    simp only [Option.map_some,fromOption,finish_pure,answer,List.map_map,Function.comp_def,
      List.zip_map_left]
    apply Responds.done
    simpa only [Prod.map, id_eq] using! encodeOutputs_ok x (ys.zip widths)

end SigabaNeo.Circuit.Direct.Compiler
