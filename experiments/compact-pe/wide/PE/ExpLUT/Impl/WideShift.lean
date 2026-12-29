import PE.ExpLUT.Impl.WideDigit
import PE.ExpLUT.Impl.Scale.Expand

/-!
# Scaling one coefficient by a wide gadget entry

Normalize the all-ones word during the first rewind and rotate the
big-endian word by h*i positions. The meaning is the reduced product
on all K-bit inputs. Neither the meaning nor the clock requires h*i < K.
-/

namespace AdvancedCryptography.ExpLUT.Arch.WideShiftTM
open Cslib Turing SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape
open SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.ExpLUTArith

def offset (K w : ℕ) := if K = 0 then 0 else w % K

theorem offset_le (K w : ℕ) : offset K w ≤ K := by
  unfold offset
  split
  · omega
  · exact (Nat.mod_lt _ (by omega)).le

def value (K h i x : ℕ) := (2^(h*i) * x) % modQ K

def component : Component where
  name := "WideShift"
  params := ["K", "h", "i"]
  inputs := [pt "x" 1 "K"]
  outputs := [pt "y" 1 "K"]
  meaning ps xs _ :=
    [[value (par ps 0) (par ps 1) (par ps 2) ((port xs 0).getD 0 0)]]

theorem inputs {ps : List ℕ} {xs : List (List ℕ)} (a : component.Admissible ps xs) :
    ∃ K h i x, ps = [K,h,i] ∧ xs = [[x]] ∧ x < 2^K :=
  WideDigitTM.inputs a

theorem word_length (K h i x : ℕ) :
    (rot (offset K (h*i)) (Component.bitsBE K x)).length = K := by
  rw [length_rot _ _ (by simp only [Component.length_bitsBE]; exact offset_le ..), Component.length_bitsBE]

theorem value_lt {K x : ℕ} (h i : ℕ) (hx : x < 2^K) : value K h i x < 2^K := by
  rcases Nat.eq_zero_or_pos K with rfl | hk
  · simp at hx
    simp [value, hx]
  · have ⟨hl,hu⟩ := Short.modulus hk
    exact (Nat.mod_lt _ hl).trans hu

theorem shaped : component.OutputsShaped := by
  intro ps xs a cs _
  obtain ⟨K,h,i,x,rfl,rfl,hx⟩ := inputs a
  simp [Component.Shaped, component, pt, Component.env, Size.eval, par, port, value_lt h i hx]

theorem cast_value (K h i x : ℕ) :
    (value K h i x : ZMod (modQ K)) = (2 ^ h)^i * (x : ZMod (modQ K)) := by
  rw [value, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul]

theorem value_eq (K h i x : ℕ) :
    value K h i x = ((2 ^ h)^i * (x : ZMod (modQ K))).val := by
  rw [value, ← ZMod.val_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul]

theorem cast_rot {K x : ℕ} (h i : ℕ) (hx : x < 2^K) :
    (bitsVal (rot (offset K (h*i)) (Component.bitsBE K x)) : ZMod (modQ K)) =
      (2 ^ h)^i * (x : ZMod (modQ K)) := by
  unfold modQ
  rw [ExpLUTScale.cast_bitsVal_rot (Component.length_bitsBE K x) (offset_le ..),
    bitsVal_bitsBE_of_lt hx, mul_comm, ← pow_mul]
  by_cases hk : K = 0
  · subst K
    simp at hx
    simp [hx]
  have hp := cast_two_pow_M K
  push_cast at hp
  unfold offset
  rw [ite_eq_right hk]
  conv_rhs => rw [← Nat.mod_add_div (h*i) K, pow_add, pow_mul, hp, one_pow, mul_one]

theorem ones_val (K : ℕ) : bitsVal (WideDigitTM.ones K) = modQ K := by
  have e : bitsVal (WideDigitTM.ones K) + 1 = 2^K := by
    induction K with
    | zero => rfl
    | succ k ih =>
      simp only [WideDigitTM.ones, List.replicate_succ, bitsVal, List.length_replicate,
        Bool.toNat_true, one_mul, pow_succ] at *
      omega
  unfold modQ
  omega

open WideDigitTM (Cell Regs Cursor R stay left right putR putL prev read move
  advance fwd rev uL uR ones empty bin ticks start)

def prepare (X : List Bool) := if X.all id then WideDigitTM.zeros X.length else X

@[simp] theorem length_prepare (X : List Bool) : (prepare X).length = X.length := by
  unfold prepare
  split <;> simp [WideDigitTM.zeros]

theorem all_iff (X : List Bool) : X.all id = true ↔ X = ones X.length := by
  induction X with
  | nil => simp [ones]
  | cons a X ih =>
    rw [List.all_cons, Bool.and_eq_true, ih, List.length_cons]
    simp [ones, List.replicate_succ]

theorem val_prepare (X : List Bool) :
    bitsVal (prepare X) = canonV X.length (bitsVal X) := by
  have he : X.all id = true ↔ bitsVal X = modQ X.length := by
    rw [all_iff]
    constructor
    · intro h
      exact (congrArg bitsVal h).trans (ones_val _)
    · intro h
      exact (eq_bitsBE rfl h).trans
        (eq_bitsBE (by simp [ones]) (ones_val X.length)).symm
  unfold prepare canonV
  simp only [he]
  unfold modQ
  split
  · exact bitsVal_replicate_false _
  · rfl

theorem rot_prepare (X : List Bool) (a : ℕ) (ha : a ≤ X.length) :
    rot a (prepare X) = prepare (rot a X) := by
  have e : (rot a X).all id = X.all id := by
    rw [rot, List.all_append, Bool.and_comm, ← List.all_append, List.take_append_drop]
  rw [prepare, prepare, e, length_rot _ _ ha]
  split
  · simp only [rot, WideDigitTM.zeros, List.drop_replicate, List.take_replicate, ← List.replicate_add]
    congr 1
    omega
  · rfl

theorem rotated {K x : ℕ} (h i : ℕ) (hx : x < 2^K) :
    rot (offset K (h*i)) (prepare (Component.bitsBE K x)) = Component.bitsBE K (value K h i x) := by
  rw [rot_prepare _ _ (by rw [Component.length_bitsBE]; exact offset_le ..)]
  apply eq_bitsBE (by rw [length_prepare, word_length])
  rw [val_prepare, word_length]
  rcases Nat.eq_zero_or_pos K with rfl | hk
  · simp at hx
    subst x
    simp [offset, rot, Component.bitsBE, canonV, value]
  rw [canonV_eq_val hk ((bitsVal_lt _).trans_le (by rw [word_length])), value_eq]
  exact congrArg ZMod.val (cast_rot h i hx)

/-! ## The six-tape transducer

The first two countdowns are exactly those of WideDigit. Tape 0 then
receives a copy of tape 3. After skipping h*i positions on this copy,
two forward passes overwrite tape 3 with the suffix and then the prefix.
The input head wraps by walking back over the whole word.
-/

inductive Q where
  | seek (idx : Bool)
  | borrow (idx : Bool)
  | save (all : Bool)
  | normalize
  | home (finish : Bool)
  | block
  | skip
  | wrap (emit : Bool)
  | back
  | clear
  | copy (second : Bool)
  | done
  deriving DecidableEq, Fintype

def encode : WideDigitTM.Q → Q
  | .seek b => .seek b
  | .borrow b => .borrow b
  | _ => .save true

def countStep (a : WideDigitTM.Q) (t : Fin 6 → Cell) :=
  let r := WideDigitTM.trans a t
  (r.1.map encode, r.2)

def trans (q : Q) (t : Fin 6 → Cell) : Option Q × Regs WideDigitTM.Op :=
  match q with
  | .seek b => countStep (.seek b) t
  | .borrow b => countStep (.borrow b) t
  | .save b =>
    match t 3 with
    | some d => (some (.save (b && d)), ⟨putR d, stay, stay, right, stay, stay⟩)
    | none => (some (if b then .normalize else .home false), ⟨left, stay, stay, left, left, left⟩)
  | .normalize =>
    if (t 3).isSome then
      (some .normalize, ⟨putL (some false), stay, stay, putL (some false), stay, stay⟩)
    else (some .block, ⟨right, stay, stay, right, stay, stay⟩)
  | .home b =>
    if (t 3).isSome then
      (some (.home b), ⟨prev (t 0), stay, stay, left, stay, stay⟩)
    else (some (if b then .done else .block), ⟨right, stay, stay, right, stay, stay⟩)
  | .block =>
    if (t 5).isSome then (some .skip, ⟨stay, stay, stay, stay, stay, putL none⟩)
    else (some .clear, ⟨stay, stay, stay, stay, stay, right⟩)
  | .skip =>
    if (t 3).isSome && !(t 0).isSome then
      (some (.wrap false), ⟨left, stay, stay, stay, stay, stay⟩)
    else if (t 4).isSome then
      (some .skip, ⟨if (t 3).isSome then right else stay, stay, stay, stay, left, stay⟩)
    else (some .back, ⟨stay, stay, stay, stay, right, stay⟩)
  | .wrap b =>
    if (t 0).isSome then (some (.wrap b), ⟨left, stay, stay, stay, stay, stay⟩)
    else (some (if b then .copy true else .skip), ⟨right, stay, stay, stay, stay, stay⟩)
  | .back =>
    if (t 4).isSome then (some .back, ⟨stay, stay, stay, stay, right, stay⟩)
    else (some .block, ⟨stay, stay, stay, stay, left, stay⟩)
  | .clear =>
    if (t 4).isSome then (some .clear, ⟨stay, stay, stay, stay, putL none, stay⟩)
    else (some (.copy false), ⟨stay, stay, stay, stay, right, stay⟩)
  | .copy b =>
    if (if b then t 3 else t 0).isSome then
      (some (.copy b), ⟨right, stay, stay, putR ((t 0).getD false), stay, stay⟩)
    else if b then (some (.home true), ⟨left, stay, stay, left, stay, stay⟩)
    else (some (.wrap true), ⟨left, stay, stay, stay, stay, stay⟩)
  | .done => (none, ⟨stay, stay, stay, stay, stay, stay⟩)

def tm : MultiTapeTM 6 Bool Q :=
  MultiTapeTM.ofTr (.seek false) fun q _ t =>
    ⟨0, (trans q t).2.get, none, (trans q t).1⟩

abbrev C := Cfg 6 Bool Q []

def cfg (q : Option Q) (r : R) : C :=
  ⟨q, 1, fun i => (r.get i).1, fun i => (r.get i).2, []⟩

noncomputable def execute (c : C) (n : ℕ) := MultiTapeTM.runFrom (tm := tm) c n

theorem execute_add (c : C) (m n : ℕ) :
    execute c (m+n) = execute (execute c m) n := MultiTapeTM.runFrom_add ..

theorem step (q : Q) (r : R) :
    execute (cfg (some q) r) 1 =
      let a := trans q (fun i => read (r.get i))
      cfg a.1 (advance r a.2) := by
  unfold execute
  rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state (q := q) rfl, tm,
    MultiTapeTM.tr_ofTr]
  rw [show (cfg (some q) r).workTapeSymbols = fun i => read (r.get i) from rfl]
  generalize trans q _ = a
  apply Cfg.ext
  · rfl
  · rfl
  · funext i
    have e : (advance r a.2).get i = move (r.get i) (a.2.get i) := by
      fin_cases i <;> rfl
    simp only [Action.apply, cfg, e, move]
    cases (a.2.get i).1 <;> rfl
  · funext i
    fin_cases i <;> rfl
  · rfl

/-- A countdown cannot be entered from any later phase of WideDigit. -/
def early : Option WideDigitTM.Q → Prop
  | some (.seek _) | some (.borrow _) | some (.save _) => True
  | _ => False

theorem prev_early (q : WideDigitTM.Q) (t : Fin 6 → Cell)
    (h : early (WideDigitTM.trans q t).1) : early (some q) := by
  cases q <;> try trivial
  all_goals simp only [WideDigitTM.trans] at h
  all_goals split_ifs at h <;> contradiction

theorem translate (q : Option WideDigitTM.Q) (r r' : R) (n : ℕ)
    (hz : r'.dst.2 = 0)
    (he : WideDigitTM.execute (WideDigitTM.cfg q r) n = WideDigitTM.cfg (some (.save true)) r') :
    early q ∧ r.dst.2 ≤ 0 ∧ (r.dst.2 = 0 → execute (cfg (q.map encode) r) n = cfg (some (.save true)) r') := by
  induction n generalizing q r with
  | zero =>
    change WideDigitTM.cfg q r = WideDigitTM.cfg (some (.save true)) r' at he
    have eq : q = some (.save true) := congrArg Cfg.state he
    subst q
    refine ⟨trivial, ?_, fun _ => ?_⟩
    · simp only [WideDigitTM.cfg, Cfg.mk.injEq] at he
      have ht : r.dst.2 = r'.dst.2 := congrFun he.2.2.2.1 3
      omega
    simp only [WideDigitTM.cfg, Cfg.mk.injEq] at he
    apply Cfg.ext
    · rfl
    · rfl
    · exact he.2.2.1
    · exact he.2.2.2.1
    · rfl
  | succ n ih =>
    cases q with
    | none =>
      have e := MultiTapeTM.runFrom_eq_of_halt WideDigitTM.tm (WideDigitTM.cfg none r)
        (show 0 ≤ n+1 by omega) rfl
      have es : (WideDigitTM.execute (WideDigitTM.cfg none r) (n+1)).state = none :=
        congrArg Cfg.state e
      rw [he] at es
      contradiction
    | some q =>
      rw [Nat.add_comm n 1, WideDigitTM.execute_add, WideDigitTM.step] at he
      have ⟨hearly,hpos,hr⟩ := ih _ _ he
      have hq := prev_early _ _ hearly
      have ep (hn : ∀ b, q ≠ .save b) :
          (advance r (WideDigitTM.trans q (fun i => read (r.get i))).2).dst = r.dst := by
        cases q <;> try contradiction
        case save b => exact False.elim (hn b rfl)
        all_goals
          rename_i b
          cases b <;> simp [WideDigitTM.trans] <;>
            split <;> simp [advance, WideDigitTM.bank]
      refine ⟨hq, ?_⟩
      cases q <;> try contradiction
      case save =>
        cases e : read (r.get 3) <;>
          simp [WideDigitTM.trans, e, early, advance, move, right] at hearly hpos
        exact ⟨by omega, fun _ => by omega⟩
      all_goals
        rw [ep (by simp)] at hpos hr
        refine ⟨hpos, fun h => ?_⟩
        rw [Nat.add_comm n 1, execute_add, Option.map_some, step]
        exact hr h

theorem prefixRun (K h i x : ℕ) :
    execute (cfg (some (.seek false)) (start K h i x)) (ticks h + ticks i) =
    cfg (some (.save true)) ⟨fwd (bin K) 0, fwd (ones (Nat.size h)) 0,
      fwd (ones (Nat.size i)) 0, fwd (Component.bitsBE K x) 0, uR h, uR i⟩ := by
  let S := fwd (bin K) 0
  let D := fwd (Component.bitsBE K x) 0
  let W := fwd (ones (Nat.size h)) 0
  have eh : WideDigitTM.execute (WideDigitTM.cfg (some (.seek false)) (start K h i x))
      (ticks h) = WideDigitTM.cfg (some (.seek true)) ⟨S,W,fwd (bin i) 0,D,uR h,empty⟩ :=
    WideDigitTM.expand false S (fwd (bin i) 0) D empty h
  refine (translate (some (.seek false)) _ _ _ rfl ?_).2.2 rfl
  rw [WideDigitTM.execute_add, eh]
  exact WideDigitTM.expand true S W D (uR h) i

section Motion
variable (w j : Cursor)

theorem save (l r k : List Bool) (h i : ℕ) (hk : k.length ≤ r.length) :
    execute (cfg (some (.save (l.all id))) ⟨fwd (l ++ k) l.length, w, j, fwd (l ++ r) l.length, uR h, uR i⟩)
      (r.length+1) =
    cfg (some (if (l ++ r).all id then .normalize else .home false))
      ⟨rev (l ++ r) (l ++ r).length, w, j, rev (l ++ r) (l ++ r).length,
      uL h, uL i⟩ := by
  induction r generalizing l k with
  | nil =>
    have : k = [] := List.length_eq_zero_iff.mp (by simpa using hk)
    subst k
    rw [List.length_nil, Nat.zero_add, step]
    simp [trans, Regs.get, advance, uL, uR]
  | cons d r ih =>
    rw [List.length_cons, show r.length+1+1 = 1+(r.length+1) by omega, execute_add, step]
    have e := ih (l ++ [d]) k.tail (by simp; simp at hk; omega)
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_cons, List.length_nil, Nat.zero_add] at e
    simpa [trans, Regs.get, advance, WideDigitTM.writeR, List.all_append] using e

theorem home (b : Bool) (X Y : List Bool) (u v : Cursor) (a k : ℕ)
    (ha : a ≤ X.length) (hak : a ≤ k) (hk : k ≤ Y.length) :
    execute (cfg (some (.home b)) ⟨rev X a,w,j,rev Y k,u,v⟩) (k+1) =
    cfg (some (if b then .done else .block)) ⟨fwd X 0,w,j,fwd Y 0,u,v⟩ := by
  induction k generalizing a with
  | zero =>
    rw [show a = 0 by omega, step]
    simp [trans, Regs.get, advance]
  | succ k ih =>
    rw [show k+1+1 = 1+(k+1) by omega, execute_add, step]
    have hm := WideDigitTM.prev_move X a ha
    simpa [trans, Regs.get, advance, hm, List.getElem?_eq_getElem (show k < Y.length from hk)]
      using ih (a-1) (by omega) (by omega) (by omega)

/-- The normalization branch writes zero on both tapes as they rewind.
It has exactly the same clock as the ordinary return pass. -/
theorem normalize (u v : Cursor) (a k : ℕ) :
    execute (cfg (some .normalize)
      ⟨rev (ones a ++ WideDigitTM.zeros k) a,w,j,rev (ones a ++ WideDigitTM.zeros k) a,u,v⟩) (a+1) =
    cfg (some .block) ⟨fwd (WideDigitTM.zeros (a+k)) 0,w,j,fwd (WideDigitTM.zeros (a+k)) 0,u,v⟩ := by
  induction a generalizing k with
  | zero =>
    rw [step]
    simp [trans, Regs.get, advance, ones]
  | succ a ih =>
    have hw := WideDigitTM.writeL (ones a) (WideDigitTM.zeros k) true false
    have hl : (ones a).length = a := by simp [ones]
    rw [hl] at hw
    have hr : (ones a ++ true :: WideDigitTM.zeros k)[a]? = some true := by
      rw [List.getElem?_append_right hl.le, hl, Nat.sub_self]
      rfl
    rw [show a+1+1 = 1+(a+1) by omega, execute_add, step,
      show ones (a+1) = ones a ++ [true] from List.replicate_succ',
      List.append_assoc, List.singleton_append, show a+1+k = a+(k+1) by omega]
    simpa [trans, Regs.get, advance, hr, hw,
      show WideDigitTM.zeros (k+1) = false :: WideDigitTM.zeros k from List.replicate_succ] using ih (k+1)

theorem prepareRun (X : List Bool) (u v : Cursor) :
    execute (cfg (some (if X.all id then .normalize else .home false))
      ⟨rev X X.length,w,j,rev X X.length,u,v⟩) (X.length+1) =
    cfg (some .block) ⟨fwd (prepare X) 0,w,j,fwd (prepare X) 0,u,v⟩ := by
  unfold prepare
  split
  · rename_i hx
    have he := normalize w j u v X.length 0
    simp only [Nat.add_zero, show WideDigitTM.zeros 0 = [] from rfl, List.append_nil,
      ← (all_iff X).mp hx] at he
    exact he
  · exact home w j false X X u v X.length X.length le_rfl le_rfl le_rfl

theorem wrap (b : Bool) (X : List Bool) (d u v : Cursor) (a : ℕ) (ha : a ≤ X.length) :
    execute (cfg (some (.wrap b)) ⟨rev X a,w,j,d,u,v⟩) (a+1) =
    cfg (some (if b then .copy true else .skip)) ⟨fwd X 0,w,j,d,u,v⟩ := by
  induction a with
  | zero =>
    rw [step]
    simp [trans, Regs.get, advance]
  | succ a ih =>
    rw [show a+1+1 = 1+(a+1) by omega, execute_add, step]
    simpa [trans, Regs.get, advance, List.getElem?_eq_getElem (show a < X.length from ha)]
      using ih (by omega)

end Motion

/-! ## Exact time of cyclic traversal

At a wrap the K left moves are paid for by the advance of the head since
the previous wrap. The extra two moves cross the blank cells at both ends.
-/

def wraps (K n : ℕ) := 0 < K ∧ offset K n + 1 = K

instance (K n : ℕ) : Decidable (wraps K n) := by unfold wraps; infer_instance

def stride (K n : ℕ) := 1 + if wraps K n then K+2 else 0

def travel (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => travel K n + stride K n

theorem offset_succ {K : ℕ} (hk : 0 < K) (n : ℕ) :
    offset K (n+1) = if wraps K n then 0 else offset K n + 1 := by
  have hn := Nat.mod_lt n hk
  simp only [wraps, offset, ite_eq_right hk.ne', hk, true_and]
  rw [← Nat.mod_add_mod n K 1]
  split
  · rename_i he
    rw [he, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem travel_bound (K n : ℕ) :
    n ≤ travel K n ∧ travel K n + offset K n ≤ 4*n := by
  induction n with
  | zero => simp [travel, offset]
  | succ n ih =>
    rw [travel, stride]
    rcases Nat.eq_zero_or_pos K with rfl | hk
    · simp [wraps, offset] at *
      omega
    rw [offset_succ hk]
    split <;> unfold wraps at * <;> omega

theorem travel_mono (K n m : ℕ) (hle : n ≤ m) : travel K n ≤ travel K m := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih => rw [travel]; omega

section Scan
variable (w j : Cursor) (X : List Bool)

def scanCfg (w j : Cursor) (X : List Bool) (v : Cursor) (h a n : ℕ) :=
  cfg (some .skip) ⟨fwd X (offset X.length n),w,j,fwd X 0,rev (ones h) a,v⟩

theorem src_ready (x : Bool) (xs : List Bool) (n : ℕ) :
    ((x :: xs)[offset (x :: xs).length n]?).isSome = true := by
  have hk : 0 < (x :: xs).length := by simp
  have hl : offset (x :: xs).length n < (x :: xs).length := by
    rw [offset, ite_eq_right hk.ne']
    exact Nat.mod_lt _ hk
  rw [List.getElem?_eq_getElem hl]
  rfl

theorem scan_one (v : Cursor) (h a n : ℕ) (ha : a < h) :
    execute (scanCfg w j X v h (a+1) n) (stride X.length n) =
    scanCfg w j X v h a (n+1) := by
  have ht : (ones h)[a]? = some true := by simp [ones, ha]
  have e : execute (scanCfg w j X v h (a+1) n) 1 =
      cfg (some .skip) ⟨if X.length = 0 then fwd X 0 else fwd X (offset X.length n + 1),
        w,j,fwd X 0,rev (ones h) a,v⟩ := by
    rw [scanCfg, step]
    cases X with
    | nil => simp [trans, Regs.get, advance, ht, offset]
    | cons x xs =>
      have hr := src_ready x xs n
      simp only [List.length_cons] at hr
      simp [trans, Regs.get, advance, ht, hr]
  rw [stride, execute_add, e]
  rcases Nat.eq_zero_or_pos X.length with hz | hk
  · have hx := List.length_eq_zero_iff.mp hz
    subst X
    simp [wraps, scanCfg, offset]
    rfl
  have h0 := List.getElem?_eq_getElem (show 0 < X.length from hk)
  rw [ite_eq_right hk.ne', scanCfg, offset_succ hk]
  by_cases hb : wraps X.length n
  · rw [ite_eq_left hb, ite_eq_left hb, hb.2, show X.length+2 = 1+(X.length+1) by omega,
      execute_add, step]
    simpa [trans, Regs.get, advance, h0] using
      wrap w j false X (fwd X 0) (rev (ones h) a) v X.length le_rfl
  · rw [ite_eq_right hb, ite_eq_right hb]
    rfl

theorem skip (v : Cursor) (h a n : ℕ) (ha : a ≤ h) :
    execute (scanCfg w j X v h a n) (travel X.length (n+a) - travel X.length n + 1) =
    cfg (some .back) ⟨fwd X (offset X.length (n+a)),w,j,fwd X 0,fwd (ones h) 0,v⟩ := by
  induction a generalizing n with
  | zero =>
    rw [Nat.add_zero n, Nat.sub_self, Nat.zero_add, scanCfg, step]
    cases X with
    | nil => simp [trans, Regs.get, advance]
    | cons x xs =>
      have hr := src_ready x xs n
      simp only [List.length_cons] at hr
      simp [trans, Regs.get, advance, hr]
  | succ a ih =>
    have hm := travel_mono X.length (n+1) (n+1+a) (by omega)
    have hs : travel X.length (n+1) = travel X.length n + stride X.length n := rfl
    rw [show n+(a+1) = n+1+a by omega,
      show travel X.length (n+1+a) - travel X.length n + 1 =
        stride X.length n + (travel X.length (n+1+a) - travel X.length (n+1) + 1) by omega,
      execute_add, scan_one _ _ _ _ _ _ _ ha, ih _ (by omega)]

theorem back (s d v : Cursor) (h a : ℕ) (ha : a ≤ h) :
    execute (cfg (some .back) ⟨s,w,j,d,fwd (ones h) a,v⟩) (h-a+1) =
    cfg (some .block) ⟨s,w,j,d,uL h,v⟩ := by
  induction ha using Nat.decreasingInduction with
  | self =>
    rw [Nat.sub_self, Nat.zero_add, step]
    simp [trans, Regs.get, advance, uL, ones]
  | of_succ a ha ih =>
    have ht : (ones h)[a]? = some true := by simp [ones, show a < h by omega]
    rw [show h-a+1 = 1 + (h-(a+1)+1) by omega, execute_add, step]
    simpa [trans, Regs.get, advance, ht] using ih

theorem blocks (h i n : ℕ) :
    execute (cfg (some .block) ⟨fwd X (offset X.length n),w,j,fwd X 0,uL h,uL i⟩)
      ((travel X.length (n+h*i) - travel X.length n) + (h+3)*i + 1) =
    cfg (some .clear) ⟨fwd X (offset X.length (n+h*i)),w,j,fwd X 0,uL h,empty⟩ := by
  induction i generalizing n with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_self, Nat.zero_add]
    rw [step]
    simp [trans, Regs.get, advance, uL, empty, ones]
  | succ i ih =>
    have e : execute
        (cfg (some .block) ⟨fwd X (offset X.length n),w,j,fwd X 0,uL h,uL (i+1)⟩) 1 =
        scanCfg w j X (uL i) h h n := by
      rw [step]
      simp [trans, Regs.get, advance, scanCfg]
      rfl
    have hm := travel_mono X.length n (n+h) (by omega)
    have hm' := travel_mono X.length (n+h) (n+h+h*i) (by omega)
    rw [show n+h*(i+1) = n+h+h*i by rw [Nat.mul_succ]; omega,
      show travel X.length (n+h+h*i) - travel X.length n + (h+3)*(i+1) + 1 =
        1 + ((travel X.length (n+h) - travel X.length n + 1) + ((h-0+1) +
        (travel X.length (n+h+h*i) - travel X.length (n+h) + (h+3)*i + 1))) by
          rw [Nat.mul_succ]; omega,
      execute_add, e, execute_add, skip _ _ _ _ _ _ _ le_rfl, execute_add,
      back _ _ _ _ _ _ _ (by omega), ih]

theorem clear (s d : Cursor) (h : ℕ) :
    execute (cfg (some .clear) ⟨s,w,j,d,uL h,empty⟩) (h+1) =
    cfg (some (.copy false)) ⟨s,w,j,d,empty,empty⟩ := by
  induction h with
  | zero =>
    rw [step]
    simp [trans, Regs.get, advance, uL, ones, empty]
  | succ h ih =>
    rw [show h+1+1 = 1+(h+1) by omega, execute_add, step]
    simpa [trans, Regs.get, advance] using ih

end Scan

/-! ## Rotated output -/

section Copy
variable (w j : Cursor)

/-- Copy one segment, stopping just before testing for the end of the pass. -/
theorem copyPart (b : Bool) (A L T P D R : List Bool) (hd : D.length = L.length) :
    execute (cfg (some (.copy b))
      ⟨fwd (A ++ L ++ T) A.length,w,j,fwd (P ++ D ++ R) P.length,empty,empty⟩) L.length =
    cfg (some (.copy b)) ⟨fwd (A ++ L ++ T) (A.length+L.length),w,j,
      fwd (P ++ L ++ R) (P.length+L.length),empty,empty⟩ := by
  induction L generalizing A P D with
  | nil =>
    have : D = [] := List.length_eq_zero_iff.mp hd
    subst D
    rfl
  | cons c L ih =>
    cases D with
    | nil => simp at hd
    | cons d D =>
      have e := ih (A ++ [c]) (P ++ [c]) D (by simpa using hd)
      simp only [List.append_assoc, List.length_append,
        List.length_singleton, List.cons_append] at e
      rw [List.length_cons, Nat.add_comm L.length 1, execute_add, step]
      have hw := WideDigitTM.writeR P (d :: (D ++ R)) c
      cases b <;> simpa [trans, Regs.get, advance, hw, Nat.add_assoc] using e

theorem turn (X : List Bool) (d : Cursor) :
    execute (cfg (some (.copy false)) ⟨fwd X X.length,w,j,d,empty,empty⟩) (1+(X.length+1)) =
    cfg (some (.copy true)) ⟨fwd X 0,w,j,d,empty,empty⟩ := by
  rw [execute_add, step]
  simpa [trans, Regs.get, advance] using wrap w j true X d empty empty X.length le_rfl

theorem finishCopy (X Y : List Bool) (a : ℕ) (ha : a ≤ X.length) (hy : Y.length = X.length) :
    execute (cfg (some (.copy true)) ⟨fwd X a,w,j,fwd Y Y.length,empty,empty⟩) (1+(Y.length+1)) =
    cfg (some .done) ⟨fwd X 0,w,j,fwd Y 0,empty,empty⟩ := by
  rw [execute_add, step]
  simpa [trans, Regs.get, advance] using
    home w j true X Y empty empty a Y.length ha (by omega) le_rfl

theorem copySplit (A B : List Bool) :
    execute (cfg (some (.copy false)) ⟨fwd (A ++ B) A.length,w,j,fwd (A ++ B) 0,empty,empty⟩)
      (3*(A ++ B).length+4) =
    cfg (some .done) ⟨fwd (A ++ B) 0,w,j,fwd (B ++ A) 0,empty,empty⟩ := by
  let X := A ++ B
  let R := X.drop B.length
  have hr : R.length = A.length := by simp [R,X]
  have eh := copyPart w j false A B [] [] (X.take B.length) R (by simp [X])
  simp only [List.append_nil, List.nil_append, List.length_nil, Nat.zero_add, show
    X.take B.length ++ R = X from List.take_append_drop ..] at eh
  have et := copyPart w j true [] A B B R [] hr
  simp only [List.append_nil, List.nil_append, List.length_nil, Nat.zero_add] at et
  have el : (B ++ A).length = (A ++ B).length := by simp [Nat.add_comm]
  have ef := finishCopy w j (A ++ B) (B ++ A) A.length (by simp) el
  rw [List.length_append] at ef
  have ew := turn w j (A ++ B) (fwd (B ++ R) B.length)
  rw [List.length_append] at ew
  rw [show 3*(A ++ B).length+4 = B.length + ((1+(A.length+B.length+1)) +
    (A.length + (1+(B.length+A.length+1)))) by simp; omega,
    execute_add, eh, execute_add, ew, execute_add, et, ef]

theorem output (X : List Bool) (a : ℕ) (ha : a ≤ X.length) :
    execute (cfg (some (.copy false)) ⟨fwd X a,w,j,fwd X 0,empty,empty⟩) (3*X.length+4) =
    cfg (some .done) ⟨fwd X 0,w,j,fwd (rot a X) 0,empty,empty⟩ := by
  have e := copySplit w j (X.take a) (X.drop a)
  rwa [List.take_append_drop, List.length_take, Nat.min_eq_left ha] at e

end Copy

/-! ## Complete run, including empty words and zero parameters -/

def finish (K h i x : ℕ) : R :=
  ⟨fwd (prepare (Component.bitsBE K x)) 0, fwd (ones (Nat.size h)) 0, fwd (ones (Nat.size i)) 0,
    fwd (Component.bitsBE K (value K h i x)) 0, empty, empty⟩

def duration (K h i : ℕ) :=
  (ticks h + ticks i) + ((K+1) + ((K+1) +
    ((travel K (h*i) + (h+3)*i + 1) + ((h+1) + (3*K+4)))))

theorem run (K h i x : ℕ) (hx : x < 2^K) :
    execute (cfg (some (.seek false)) (start K h i x)) (duration K h i) =
      cfg (some .done) (finish K h i x) := by
  let X := prepare (Component.bitsBE K x)
  let W := fwd (ones (Nat.size h)) 0
  let J := fwd (ones (Nat.size i)) 0
  have hl : X.length = K := by simp [X]
  have es := save W J [] (Component.bitsBE K x) (bin K) h i (by simp [bin, ArithAddTM.size_le_self])
  simp only [List.nil_append, List.length_nil, List.all_nil, Component.length_bitsBE] at es
  have eh := prepareRun W J (Component.bitsBE K x) (uL h) (uL i)
  rw [Component.length_bitsBE] at eh
  have eb := blocks W J X h i 0
  have eo : offset K 0 = 0 := by simp [offset]
  simp only [hl, eo, Nat.zero_add, travel, Nat.sub_zero] at eb
  have ey := output W J X (offset K (h*i)) (by rw [hl]; exact offset_le ..)
  have ev : rot (offset K (h*i)) X = Component.bitsBE K (value K h i x) :=
    rotated h i hx
  rw [hl, ev] at ey
  rw [duration, execute_add, prefixRun, execute_add, es, execute_add, eh]
  change execute (cfg (some .block) ⟨fwd X 0,W,J,fwd X 0,uL h,uL i⟩) _ = _
  rw [execute_add, eb, execute_add, clear, ey]
  rfl

def steps (ps : List ℕ) := duration (par ps 0) (par ps 1) (par ps 2) + 1

def cost : Size := .add (.add "K" "h") (.add "i" (.mul "h" "i"))

theorem bounds (K h i : ℕ) :
    5*K + 5*h + 7*i + 2*(h*i) + 13 ≤ duration K h i + 1 ∧
    duration K h i + 1 ≤ 5*K + 7*h + 9*i + 5*(h*i) + 13 := by
  have eh := WideDigitTM.ticks_bound h
  have ei := WideDigitTM.ticks_bound i
  have et := travel_bound K (h*i)
  unfold duration
  rw [Nat.add_mul]
  omega

theorem travel_short (K n : ℕ) (hn : n < K) : travel K n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : ¬ wraps K n := by
      unfold wraps offset
      rw [ite_eq_right (by omega : K ≠ 0), Nat.mod_eq_of_lt (by omega : n < K)]
      omega
    rw [travel, stride, ite_eq_right h, ih (by omega)]

/-- No traversal wraps on a scheduled call. -/
theorem short_steps {K h i : ℕ} (hi : h*i < K) :
    steps [K,h,i] = ticks h + ticks i + 5*K + 2*(h*i) + 3*i + h + 9 := by
  change duration K h i + 1 = _
  rw [duration, travel_short _ _ hi, Nat.add_mul]
  omega

theorem scheduled (h τ i : ℕ) (hh : 0 < h) (hi : i < τ) :
    5*(h*τ)+13 ≤ steps [h*τ,h,i] ∧ steps [h*τ,h,i] ≤ 16*(h*τ)+9 := by
  have h1 : h*i + h ≤ h*τ := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hi
  have h2 : i ≤ h*i := Nat.le_mul_of_pos_left _ hh
  have h3 := Nat.mul_lt_mul_of_pos_left hi hh
  have eh := WideDigitTM.ticks_bound h
  have ei := WideDigitTM.ticks_bound i
  rw [short_steps h3]
  omega

/-- Total scalar work for one coefficient across the entire gadget. -/
theorem columns (h τ : ℕ) (hh : 0 < h) :
    τ * (5*(h*τ)+13) ≤ ∑ i ∈ Finset.range τ, steps [h*τ,h,i] ∧
    (∑ i ∈ Finset.range τ, steps [h*τ,h,i]) ≤ τ * (16*(h*τ)+9) := by
  constructor
  · simpa using Finset.sum_le_sum (s := Finset.range τ)
      (fun i hi => (scheduled h τ i hh (Finset.mem_range.mp hi)).1)
  · simpa using Finset.sum_le_sum (s := Finset.range τ)
      (fun i hi => (scheduled h τ i hh (Finset.mem_range.mp hi)).2)

theorem tight :
    ∃ C, 0 < C ∧ ∀ ps, ps.length = component.params.length →
      steps ps ≤ C * (cost.eval 0 (component.env ps) + 1) ∧
      cost.eval 0 (component.env ps) ≤ C * steps ps := by
  refine ⟨13, by decide, ?_⟩
  intro ps hp
  change ps.length = 3 at hp
  match ps, hp with
  | [K,h,i], _ =>
    have ⟨lo,hi⟩ := bounds K h i
    change duration K h i + 1 ≤ 13 * (K+h+(i+h*i)+1) ∧
      K+h+(i+h*i) ≤ 13 * (duration K h i + 1)
    omega

def result (K h i x : ℕ) : ComponentMachines.Store 6 :=
  ![prepare (Component.bitsBE K x), ones (Nat.size h), ones (Nat.size i),
    Component.bitsBE K (value K h i x), [], []]

theorem initial (K h i x : ℕ) :
    wordsCfg [] (some tm.q₀) (component.inputStore 6 [K,h,i] [[x]]) [] =
      cfg (some (.seek false)) (start K h i x) := by
  apply Cfg.ext
  · rfl
  · rfl
  · funext k
    fin_cases k <;> try rfl
    change tapeOfList (Component.bitsBE K x ++ []) = tapeOfList (Component.bitsBE K x)
    rw [List.append_nil]
  · funext k
    fin_cases k <;> rfl
  · rfl

theorem final_cfg (K h i x : ℕ) :
    cfg none (finish K h i x) = wordsCfg [] none (result K h i x) [] := by
  apply Cfg.ext
  · rfl
  · rfl
  · funext k
    fin_cases k <;> rfl
  · funext k
    fin_cases k <;> rfl
  · rfl

theorem det (K h i x : ℕ) (hx : x < 2^K) :
    DetRun tm (component.inputStore 6 [K,h,i] [[x]]) (steps [K,h,i]) (result K h i x) := by
  let c := cfg (some (.seek false)) (start K h i x)
  have he : execute c (duration K h i + 1) = wordsCfg [] none (result K h i x) [] := by
    rw [execute_add, show execute c (duration K h i) = _ from run K h i x hx, step]
    simpa [trans, advance, finish] using final_cfg K h i x
  unfold DetRun
  rw [initial]
  refine ⟨⟨?_,?_⟩,he⟩
  · change (execute c (duration K h i + 1)).state = none
    rw [he]; rfl
  · intro t ht halt
    have hle : t ≤ duration K h i := Nat.le_of_lt_succ ht
    have e := MultiTapeTM.runFrom_eq_of_halt tm c hle halt
    have e' : (execute c (duration K h i)).state = none := (congrArg Cfg.state e).trans halt
    rw [show execute c (duration K h i) = _ from run K h i x hx] at e'
    contradiction

theorem implements :
    (toComponent (MultiTapePTM.ofDeterministic tm : PM 6 _)).Implements component steps := by
  refine implements_det tm component steps (fun _ => rfl) ?_
  intro ps xs a
  obtain ⟨K,h,i,x,rfl,rfl,hx⟩ := inputs a
  refine ⟨_, det K h i x hx, ?_⟩
  intro k hk
  fin_cases k <;> first | rfl | simp at hk
  change Component.bitsBE K (value K h i x) = Component.bitsBE K (value K h i x) ++ []
  rw [List.append_nil]

end AdvancedCryptography.ExpLUT.Arch.WideShiftTM

namespace AdvancedCryptography.ExpLUT.Arch
open SigabaNeo.Circuit SigabaNeo.ComponentMachines WideShiftTM

def WideShift := WideShiftTM.component

/-- The output port contains the canonical coefficient of the scaled ring element. -/
theorem WideShift.meaning_coeff (K h i : ℕ) [NeZero (modQ K)] (x : ZMod (modQ K)) :
    WideShift.meaning [K,h,i] [[x.val]] [] = [[((2^h)^i * x).val]] := by
  change [[value K h i x.val]] = _
  rw [value_eq, ZMod.natCast_zmod_val]

noncomputable def WideShift.tm : Impl WideShift where
  label := "tm"
  cost := WideShiftTM.cost
  steps := WideShiftTM.steps
  size := 6 * Fintype.card Q * 3 ^ 6 * ComponentMachine.entryBits 6 (Fintype.card Q)
  shaped := WideShiftTM.shaped
  machine := ⟨_, WideShiftTM.implements, show (4 : ℕ) ≤ 6 by decide,
    by rw [descLen_toComponent]⟩
  tight := WideShiftTM.tight

end AdvancedCryptography.ExpLUT.Arch
