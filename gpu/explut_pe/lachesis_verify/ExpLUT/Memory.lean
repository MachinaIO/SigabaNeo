import ExpLUT.Aut
import ExpLUT.Launch

/-! Sequential memory semantics for the single-lane aut probe.
Each launch reads its arguments and the previous synchronized snapshot. A
terminal store updates the next snapshot at its resolved byte addresses.
This models visibility across waits, without a weak-memory safety claim. -/
namespace ExpLUT
open Lachesis Lachesis.Front

structure Arena where
  base : Nat
  size : Nat
  limit : base + size ≤ B

/-- Absolute byte addresses. None is an unwritten byte. -/
abbrev ByteMemory := Nat → Option (Fin 256)

def byteOf (v j : Nat) : Fin 256 :=
  ⟨bits v (8*j) 8, Nat.mod_lt _ (by decide : 0 < 2^8)⟩

def storeWord (m : ByteMemory) (p v : Nat) : ByteMemory := fun x =>
  if p ≤ x ∧ x < p + 8 then some (byteOf v (x-p)) else m x

def HoldsWord (m : ByteMemory) (p v : Nat) : Prop :=
  v < B ∧ ∀ j < 8, m (p+j) = some (byteOf v j)

def HoldsArray (m : ByteMemory) (p n : Nat) (f : Nat → Nat) : Prop :=
  ∀ i < n, HoldsWord m (p+8*i) (f i)

def Arena.Buffer (r : Arena) (p n : Nat) : Prop :=
  p % 8 = 0 ∧ r.base ≤ p ∧ p + 8*n ≤ r.base + r.size

def Separate (p q n : Nat) : Prop := p + 8*n ≤ q ∨ q + 8*n ≤ p

def UnchangedOutside (m m' : ByteMemory) (p n : Nat) : Prop :=
  ∀ x, x < p ∨ p + 8*n ≤ x → m' x = m x

theorem storeWord_holds (m : ByteMemory) (p v : Nat) (hv : v < B) :
    HoldsWord (storeWord m p v) p v := by
  refine ⟨hv, fun j hj => ?_⟩
  simp [storeWord, hj]

theorem storeWord_frame (m : ByteMemory) (p v : Nat) :
    UnchangedOutside m (storeWord m p v) p 1 := by
  intro x hx
  exact ite_eq_right (by omega)

theorem HoldsArray.frame {m m' : ByteMemory} {p q n : Nat} {f : Nat → Nat}
    (h : HoldsArray m p n f) (sep : Separate p q n) (frame : UnchangedOutside m m' q n) :
    HoldsArray m' p n f := by
  intro i hi
  refine ⟨(h i hi).1, fun j hj => ?_⟩
  rw [frame _ (by unfold Separate at sep; omega)]
  exact (h i hi).2 j hj

def autLayout : Vars := ⟨[
  ⟨"aut_param_0", .param, 262144, 8, 8, []⟩,
  ⟨"aut_param_1", .param, 524288, 8, 8, []⟩,
  ⟨"aut_param_2", .param, 786432, 8, 8, []⟩,
  ⟨"aut_param_3", .param, 1048576, 8, 8, []⟩,
  ⟨"aut_param_4", .param, 1310720, 4, 4, []⟩]⟩

def autKernel : KDecoded :=
  { body := autBody, sregs := [], V := autLayout, ext := none,
    dirs := [], peers := false, paired := false, warned := {} }

def scalarLaunch (r : Arena) (m : ByteMemory) (args : List Nat) : KLaunch :=
  { grid := (1,1,1), block := (1,1,1), dyn := 0, args,
    allocs := [⟨r.base, r.size, fun j => m (r.base+j)⟩] }

/-- The entire resolved footprint, including the parameter space, has the
    little-endian bytes of the read value in this launch's initial state. -/
def ReadFrom (l : KLaunch) (d : KDecoded) : Access → Prop
  | .read sp k p v =>
    v < 2^(8*k) ∧ ∃ ls, (l.env d 0 0).elems sp k 1 p = some [ls] ∧
      ls.map (l.init d) = (List.range k).map fun j => Val.num (byteOf v j).val
  | _ => False

def heapWord (r : Arena) (p : Nat) : List Loc :=
  (List.range 8).map fun j => Loc.heap 0 (p+j-r.base)

/-- A complete one-store trace and the memory published at its wait. -/
structure SingleStore (r : Arena) (d : KDecoded) (args : List Nat) (m m' : ByteMemory)
    (reads : List Access) (p v : Nat) : Prop where
  validLaunch : (scalarLaunch r m args).Admits d
  path : let e := (scalarLaunch r m args).env d 0 0
         Progress e e.start (reads ++ [.write p v])
  inputs : ∀ a ∈ reads, ReadFrom (scalarLaunch r m args) d a
  output : ((scalarLaunch r m args).env d 0 0).elems (.sp .global) 8 1 p =
    some [heapWord r p]
  fits : v < B
  published : m' = storeWord m p v

private theorem same_bytes {x y : Nat} (k : Nat)
    (eq : ∀ j < k, bits x (8*j) 8 = bits y (8*j) 8) :
    x % (2^(8*k)) = y % (2^(8*k)) := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, Nat.mod_mul, Nat.mod_mul (x := y),
      ih (fun j hj => eq j (by omega)), show x / 2^(8*k) % 2^8 = y / 2^(8*k) % 2^8
        from eq k (Nat.lt_succ_self _)]

theorem ReadFrom.unique {l d sp k p v w}
    (h : ReadFrom l d (.read sp k p v)) (h' : ReadFrom l d (.read sp k p w)) : v = w := by
  obtain ⟨hv, ls, he, hb⟩ := h
  obtain ⟨hw, ls', he', hb'⟩ := h'
  rw [he] at he'
  cases he'
  have bytes := List.map_inj_left.mp (hb.symm.trans hb')
  rw [← Nat.mod_eq_of_lt hv, ← Nat.mod_eq_of_lt hw]
  apply same_bytes
  intro j hj
  exact Val.num.inj (bytes j (List.mem_range.mpr hj))

private theorem read_backed {l d a} (h : ReadFrom l d a) :
    Access.backed (l.env d 0 0) a := by
  cases a with
  | read => obtain ⟨hv, ls, he, _⟩ := h; exact ⟨hv,ls,he⟩
  | _ => exact False.elim h

private theorem mapSome {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, h x List.mem_cons_self, ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))]
    rfl

private theorem arena_locate {r : Arena} (m : ByteMemory) (args : List Nat) {x al : Nat}
    (hx : r.base ≤ x) (hx' : x < r.base+r.size) (ha : x % al = 0) :
    ((scalarLaunch r m args).env autKernel 0 0).locate (.sp .global) al x =
      some (.heap 0 (x-r.base)) := by
  change (scalarLaunch r m args).allocLoc al x = _
  simp [KLaunch.allocLoc, scalarLaunch, ha, hx, hx']

theorem arena_elems {r : Arena} (m : ByteMemory) (args : List Nat) {p : Nat}
    (hp : r.Buffer p 1) :
    ((scalarLaunch r m args).env autKernel 0 0).elems (.sp .global) 8 1 p =
      some [heapWord r p] := by
  obtain ⟨ha,hl,hr⟩ := hp
  let e := (scalarLaunch r m args).env autKernel 0 0
  have loc : e.locate (.sp .global) (8*1) p = some (.heap 0 (p-r.base)) :=
    arena_locate m args hl (by omega) ha
  have ls : (List.range 8).mapM (fun j => e.locate (.sp .global) 1 (p+0*8+j)) =
      some (heapWord r p) := by
    apply mapSome
    intro j hj
    have := List.mem_range.mp hj
    exact arena_locate m args (by omega) (by omega) (Nat.mod_one _)
  change e.elems _ _ _ _ = _
  unfold Env.elems
  rw [loc, show List.range 1 = [0] by rfl, List.mapM_cons]
  rw [ls]
  rfl

theorem arena_read {r : Arena} {m : ByteMemory} (args : List Nat) {p v : Nat}
    (hp : r.Buffer p 1) (hv : HoldsWord m p v) :
    ReadFrom (scalarLaunch r m args) autKernel (.read (.sp .global) 8 p v) := by
  refine ⟨hv.1, _, arena_elems m args hp, ?_⟩
  rw [heapWord, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have hl : r.base ≤ p+j := Nat.le_trans hp.2.1 (Nat.le_add_right ..)
  change (match m (r.base + (p+j-r.base)) with
          | some n => Val.num n.val
          | none => Val.leftover) = _
  rw [Nat.add_sub_of_le hl, hv.2 j (List.mem_range.mp hj)]

/-- Parameter resolution is independent of heap placement, bytes and arguments. -/
private theorem param_elems (r : Arena) (m : ByteMemory) (args : List Nat) (k addr : Nat) :
    ((scalarLaunch r m args).env autKernel 0 0).elems (.sp .param) k 1 addr =
      ((scalarLaunch ⟨1,8,by decide⟩ (fun _ => none) []).env autKernel 0 0).elems
        (.sp .param) k 1 addr := by
  unfold Env.elems
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem aut_args (r : Arena) (m : ByteMemory) {p a s k e : Nat}
    (hp : p < B) (ha : a < B) (hs : s < B) (hk : k < B) (he : e < 2^32) :
    ∀ x ∈ autParams p a s k e, ReadFrom (scalarLaunch r m [p,a,s,k,e]) autKernel x := by
  intro x hx
  change x ∈ [Access.read (.sp .param) 8 262144 p, .read (.sp .param) 8 524288 a,
    .read (.sp .param) 8 786432 s, .read (.sp .param) 8 1048576 k,
    .read (.sp .param) 4 1310720 e] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact ⟨hp, (List.range 8).map (Loc.byte "aut_param_0" none), by rw [param_elems]; decide +kernel, rfl⟩
  · exact ⟨ha, (List.range 8).map (Loc.byte "aut_param_1" none), by rw [param_elems]; decide +kernel, rfl⟩
  · exact ⟨hs, (List.range 8).map (Loc.byte "aut_param_2" none), by rw [param_elems]; decide +kernel, rfl⟩
  · exact ⟨hk, (List.range 8).map (Loc.byte "aut_param_3" none), by rw [param_elems]; decide +kernel, rfl⟩
  · exact ⟨he, (List.range 4).map (Loc.byte "aut_param_4" none), by rw [param_elems]; decide +kernel, rfl⟩

private theorem aut_admits (r : Arena) (m : ByteMemory) {p a s k e : Nat}
    (hp : p < B) (ha : a < B) (hs : s < B) (hk : k < B) (he : e < 2^32) :
    (scalarLaunch r m [p,a,s,k,e]).Admits autKernel := by
  refine ⟨by simp [scalarLaunch], by simp [scalarLaunch], rfl,
    ?_, ?_, ?_, ?_, .nil, ?_, rfl, rfl⟩
  · intro q n h
    simp [autKernel, KDecoded.params, autLayout, scalarLaunch] at h
    rcases h with h|h|h|h|h <;> obtain ⟨rfl, rfl⟩ := h
    · exact hp
    · exact ha
    · exact hs
    · exact hk
    · exact he
  · intro A h
    rw [List.mem_singleton.mp h]
    exact r.limit
  · intro i j A A' hi hj hne
    have ei := List.getElem?_eq_some_iff.mp hi
    have ej := List.getElem?_eq_some_iff.mp hj
    have hi' : i < 1 := ei.1
    have hj' : j < 1 := ej.1
    omega
  · intro _ _ c t n _ _
    rw [Vars.locateIn_generic]
    split_ifs <;> rfl
  · intro _ h
    exact False.elim (List.not_mem_nil h)

private theorem reverse_lt (e i r : Nat) (hr : r < 2^i) (x : Nat) :
    reverseLoop e x r < 2^(e+i) := by
  induction e generalizing i r x with
  | zero => simpa [reverseLoop]
  | succ e ih =>
    rw [reverseLoop, Nat.succ_add, ← Nat.add_succ]
    exact ih _ _ (by rw [pow_succ]; omega) _

theorem sourceSlot_lt (s e k : Nat) : sourceSlot s (2^e) k < 2^e := by
  unfold sourceSlot
  rw [Nat.log_pow (by decide : 1 < 2)]
  exact reverse_lt e 0 0 (by decide) _

theorem slot_buffer {p n i : Nat} {r : Arena} (hp : r.Buffer p n) (hi : i < n) :
    r.Buffer (p+8*i) 1 := by
  unfold Arena.Buffer at *
  omega

theorem atSlot_eq {p i : Nat} (h : p + 8*i < B) : atSlot p i = p + 8*i := by
  simp only [atSlot, address, add, shl, AluOp.apply, ofInt, Nat.shiftLeft_eq]
  change (((((p + i * 8 % B) % B : Nat):Int) + 0) % 2^64).toNat = _
  unfold B at *
  omega

def autReads (p a s k e v : Nat) : List Access :=
  autParams p a s k e ++ [.read (.sp .global) 8 (a + 8*sourceSlot s (2^e) k) v]

theorem aut_store {r : Arena} {m : ByteMemory} {p a s k e v : Nat}
    (hp : r.Buffer p (2^e)) (ha : r.Buffer a (2^e)) (hs : s < 2^e)
    (he : e ≤ 31) (hk : k < 2*2^e) (hv : HoldsWord m (a+8*sourceSlot s (2^e) k) v) :
    SingleStore r autKernel [p,a,s,k,e] m (storeWord m (p+8*s) v)
      (autReads p a s k e v) (p+8*s) v := by
  have src := slot_buffer ha (sourceSlot_lt s e k)
  have dst := slot_buffer hp hs
  have lim := r.limit
  have hn : 2^e ≤ 2^31 := Nat.pow_le_pow_right (by decide) he
  have bp : p < B := by have := dst.2.2; omega
  have ba : a < B := by have := src.2.2; omega
  have bs : s < B := by unfold B; omega
  have bk : k < B := by unfold B; omega
  have be : e < 2^32 := by omega
  have inp : ∀ x ∈ autReads p a s k e v,
      ReadFrom (scalarLaunch r m [p,a,s,k,e]) autKernel x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact aut_args r m bp ba bs bk be x hx
    · rw [List.mem_singleton.mp hx]
      exact arena_read _ src hv
  have out := arena_elems m [p,a,s,k,e] dst
  refine ⟨aut_admits r m bp ba bs bk be, ?_, inp, out, hv.1, rfl⟩
  have h := aut p a s k e v he hk hv.1
  rw [atSlot_eq (p := a) (by have := src.2.2; omega),
      atSlot_eq (p := p) (by have := dst.2.2; omega)] at h
  unfold autReads
  rw [List.append_assoc]
  apply h.launch _ _ _ _ rfl
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact read_backed (inp _ (List.mem_append_left _ hx))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl
    · exact read_backed (arena_read _ src hv)
    · exact ⟨_, out⟩

/-- A gather of n slots, one synchronized scalar launch per slot.
    The intermediate memory and each loaded value are existential. -/
inductive Gather (r : Arena) (p a k e : Nat) (m : ByteMemory) : Nat → ByteMemory → Prop
  | start : Gather r p a k e m 0 m
  | next {i u w v} : Gather r p a k e m i u →
      SingleStore r autKernel [p,a,i,k,e] u w (autReads p a i k e v) (p+8*i) v →
      Gather r p a k e m (i+1) w

theorem Gather.deterministic {r p a k e m n u w}
    (h : Gather r p a k e m n u) (h' : Gather r p a k e m n w) : u = w := by
  induction h generalizing w with
  | start => cases h'; rfl
  | @next i old new v _ step ih =>
    cases h' with
    | next prev step' =>
      obtain rfl := ih prev
      have read := step.inputs _ (List.mem_append_right _ List.mem_cons_self)
      have read' := step'.inputs _ (List.mem_append_right _ List.mem_cons_self)
      obtain rfl := ReadFrom.unique read read'
      exact step.published.trans step'.published.symm

def gatherValues (f : Nat → Nat) (k e i : Nat) := f (sourceSlot i (2^e) k)

private theorem extend_array {m : ByteMemory} {p n : Nat} {f : Nat → Nat}
    (h : HoldsArray m p n f) (hv : f n < B) :
    HoldsArray (storeWord m (p+8*n) (f n)) p (n+1) f := by
  intro i hi
  by_cases he : i = n
  · subst i
    exact storeWord_holds _ _ _ hv
  have old := h i (by omega)
  refine ⟨old.1, fun j hj => ?_⟩
  rw [storeWord_frame _ _ _ _ (by omega)]
  exact old.2 j hj

theorem aut_gather {r : Arena} {m : ByteMemory} {p a k e : Nat} {f : Nat → Nat}
    (hp : r.Buffer p (2^e)) (ha : r.Buffer a (2^e)) (sep : Separate a p (2^e))
    (he : e ≤ 31) (hk : k < 2*2^e) (input : HoldsArray m a (2^e) f) :
    ∃ w, Gather r p a k e m (2^e) w ∧ HoldsArray w p (2^e) (gatherValues f k e) ∧
      UnchangedOutside m w p (2^e) := by
  suffices ∀ n ≤ 2^e, ∃ w, Gather r p a k e m n w ∧
      HoldsArray w p n (gatherValues f k e) ∧ UnchangedOutside m w p n from
    this _ (Nat.le_refl _)
  intro n hn
  induction n with
  | zero => exact ⟨m, .start, fun i hi => by omega, fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨u, run, partialOut, frame⟩ := ih (by omega)
    have keep : UnchangedOutside m u p (2^e) := fun x hx => frame x (by omega)
    have src := input.frame sep keep _ (sourceSlot_lt i e k)
    refine ⟨_, .next run (aut_store hp ha hn he hk src), extend_array partialOut src.1, ?_⟩
    intro x hx
    rw [storeWord_frame _ _ _ _ (by omega), frame x (by omega)]

/-- The second gather gets every read from the synchronized stores of the
    first. Its destination may reuse the original input region. -/
theorem aut_pipeline {r : Arena} {m : ByteMemory} {a p q k l e : Nat} {f : Nat → Nat}
    (ha : r.Buffer a (2^e)) (hp : r.Buffer p (2^e)) (hq : r.Buffer q (2^e))
    (hap : Separate a p (2^e)) (hpq : Separate p q (2^e))
    (he : e ≤ 31) (hk : k < 2*2^e) (hl : l < 2*2^e)
    (input : HoldsArray m a (2^e) f) :
    ∃ u w, Gather r p a k e m (2^e) u ∧ Gather r q p l e u (2^e) w ∧
      HoldsArray w q (2^e) (gatherValues (gatherValues f k e) l e) ∧
      HoldsArray w p (2^e) (gatherValues f k e) ∧
      UnchangedOutside m u p (2^e) ∧ UnchangedOutside u w q (2^e) := by
  obtain ⟨u, first, mid, keep⟩ := aut_gather hp ha hap he hk input
  obtain ⟨w, second, out, frame⟩ := aut_gather hq hp hpq he hl mid
  exact ⟨u, w, first, second, out, mid.frame hpq frame, keep, frame⟩

/-- Decode the bytes at a global address. The default branch for unwritten
    bytes is excluded by HoldsWord on all certified loads. -/
def unpack (m : ByteMemory) (p : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => unpack m p k + 2^(8*k) * ((m (p+k)).getD 0).val

theorem HoldsWord.unpack_eq {m p v} (h : HoldsWord m p v) : unpack m p 8 = v := by
  have aux (k : Nat) (hk : k ≤ 8) : unpack m p k = v % 2^(8*k) := by
    induction k with
    | zero => simp [unpack, Nat.mod_one]
    | succ k ih =>
      rw [unpack, h.2 k hk, ih (by omega), Nat.mul_succ, pow_add, Nat.mod_mul]
      rfl
  exact (aux 8 le_rfl).trans (Nat.mod_eq_of_lt h.1)

private theorem heap_read {r m args p v}
    (h : ReadFrom (scalarLaunch r m args) autKernel (.read (.sp .global) 8 p v))
    (hp : r.Buffer p 1) : HoldsWord m p v := by
  obtain ⟨hv, ls, loc, bytes⟩ := h
  rw [arena_elems m args hp] at loc
  cases loc
  rw [heapWord, List.map_map] at bytes
  refine ⟨hv, fun j hj => ?_⟩
  have b := List.map_inj_left.mp bytes j (List.mem_range.mpr hj)
  have hl : r.base ≤ p+j := Nat.le_trans hp.2.1 (Nat.le_add_right ..)
  change (match m (r.base + (p+j-r.base)) with
          | some n => Val.num n.val
          | none => Val.leftover) = Val.num (byteOf v j).val at b
  rw [Nat.add_sub_of_le hl] at b
  cases hx : m (p+j) with
  | none => rw [hx] at b; cases b
  | some n =>
    rw [hx] at b
    exact congrArg some (Fin.ext (Val.num.inj b))

/-- Local interpreter for the aut probe schedule only. -/
def probeRun (m : ByteMemory) : Action → ByteMemory
  | .grid (.autProbe p a i k e) 1 =>
    storeWord m (p+8*i) (unpack m (a+8*sourceSlot i (2^e) k) 8)
  | _ => m

def probeJobs (p a k e n : Nat) : List Action :=
  (List.range n).map fun i => .grid (.autProbe p a i k e) 1

/-- The synchronized snapshot in each certified trace is exactly the state
    reached by the byte interpreter. No trace values are interpreter inputs. -/
theorem Gather.run {r p a k e m n w} (h : Gather r p a k e m n w)
    (ha : r.Buffer a (2^e)) : (probeJobs p a k e n).foldl probeRun m = w := by
  induction h with
  | start => rfl
  | @next i u w v _ step ih =>
    have read := step.inputs _ (List.mem_append_right _ List.mem_cons_self)
    have input := heap_read read (slot_buffer ha (sourceSlot_lt i e k))
    unfold probeJobs at ih ⊢
    rw [List.range_succ, List.map_append, List.foldl_append, ih]
    change storeWord u (p+8*i) (unpack u (a+8*sourceSlot i (2^e) k) 8) = w
    rw [input.unpack_eq, step.published]

theorem aut_events {r : Arena} {m : ByteMemory} {a p q k l e : Nat} {f : Nat → Nat}
    (ha : r.Buffer a (2^e)) (hp : r.Buffer p (2^e)) (hq : r.Buffer q (2^e))
    (hap : Separate a p (2^e)) (hpq : Separate p q (2^e))
    (he : e ≤ 31) (hk : k < 2*2^e) (hl : l < 2*2^e)
    (input : HoldsArray m a (2^e) f) :
    ∃ u w, Gather r p a k e m (2^e) u ∧ Gather r q p l e u (2^e) w ∧
      ((probeJobs p a k e (2^e) ++ probeJobs q p l e (2^e)).flatMap emit).foldlM
        (advanceWith probeRun) (.ready m) = some (.ready w) ∧
      (∀ i < 2^e, unpack w (q+8*i) 8 = f (sourceSlot (sourceSlot i (2^e) l) (2^e) k)) ∧
      UnchangedOutside m u p (2^e) ∧ UnchangedOutside u w q (2^e) := by
  obtain ⟨u,w,h1,h2,out,_,keep,frame⟩ := aut_pipeline ha hp hq hap hpq he hk hl input
  refine ⟨u,w,h1,h2,?_, fun i hi => (out i hi).unpack_eq, keep, frame⟩
  rw [serial_effect, List.foldl_append, h1.run ha, h2.run hp]

#print axioms slot_buffer
#print axioms arena_elems
#print axioms arena_read
#print axioms Gather.run
#print axioms HoldsWord.unpack_eq
#print axioms aut_events
#print axioms ReadFrom.unique
#print axioms Gather.deterministic
#print axioms aut_gather
#print axioms aut_pipeline
#print axioms storeWord_holds
#print axioms storeWord_frame
#print axioms HoldsArray.frame
#print axioms sourceSlot_lt
#print axioms atSlot_eq
#print axioms aut_store
end ExpLUT
