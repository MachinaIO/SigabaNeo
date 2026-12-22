import ExpLUT.InitOutputs

/-! Lane-local bytes in the exact depot of each entry. The same numeric
offset in two lanes denotes distinct locations. Reading one slot never
needs an assumption about any of the surrounding private scratch. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000


def Lane.byte (l : Lane) (j : Nat) := Loc.byte l.a.depot (privatePlace 32 l.i) j
def Lane.chunk (l : Lane) (a k : Nat) := (List.range k).map (fun j => l.byte (a+j))
def Lane.resident (l : Lane) (m : Bytes) (off k : Nat) (x : Nat → Nat) :=
  ∀ i < k, x i < B ∧ ∀ j < 8, m[l.byte (off+8*i+j)]? = some (byteOf (x i) j)

theorem privateApart (l r : Lane) (i j : Nat) (ne : l.i ≠ r.i) : l.byte i ≠ r.byte j := by
  simp [Lane.byte,privatePlace]
  intros; omega

variable {l : Lane} {m : Bytes} {r : RF} {base off ptr d x v : Nat}
namespace Local

theorem atByte (l : Lane) (m : Bytes) {a : Nat} (ok : a < l.a.bytes) :
    (l.w m).e.locate (.sp .local) 1 (786432+a) = some (l.byte a) := by
  change ((l.a.kernel l.body).vars 0).locate (l.i/32) (l.i%32) .local 1 (786432+a) = _
  simp [Mode.kernel,KDecoded.vars,Vars.locate,Lane.byte,privatePlace,ok,Nat.mod_one]

theorem atWord (l : Lane) (m : Bytes) {a : Nat} (ok : a < l.a.bytes) (al : a%8 = 0) :
    (l.w m).e.locate (.sp .local) (8*1) (786432+a) = some (l.byte a) := by
  change ((l.a.kernel l.body).vars 0).locate (l.i/32) (l.i%32) .local (8*1) (786432+a) = _
  simp [Mode.kernel,KDecoded.vars,Vars.locate,Lane.byte,privatePlace,ok,al]
  split <;> simp

theorem atChunk (l : Lane) (m : Bytes) {a k : Nat} (ok : a+k ≤ l.a.bytes) :
    (List.range k).mapM (fun j => (l.w m).e.locate (.sp .local) 1 (786432+a+j)) =
      some (l.chunk a k) := by
  suffices aux : ∀ js : List Nat, (∀ j ∈ js, j < k) →
      js.mapM (fun j => (l.w m).e.locate (.sp .local) 1 (786432+a+j)) =
      some (js.map (fun j => l.byte (a+j))) from
    aux _ (fun _ hj => List.mem_range.mp hj)
  intro js
  induction js with
  | nil => exact fun _ => rfl
  | cons j js ih =>
    intro small
    have := small j List.mem_cons_self
    rw [List.mapM_cons,Nat.add_assoc,atByte l m (by omega),
      ih (fun i hi => small i (List.mem_cons_of_mem _ hi))]
    rfl

theorem word (l : Lane) (m : Bytes) {a : Nat} (ok : a+8 ≤ l.a.bytes) (al : a%8 = 0) :
    (l.w m).e.elems (.sp .local) 8 1 (786432+a) = some [l.chunk a 8] := by
  simp only [Env.elems,atWord l m (by omega) al,
    show List.range 1 = [0] by rfl,List.mapM_cons,Nat.zero_mul,Nat.add_zero,
    List.mapM_nil,atChunk l m ok]
  rfl

theorem accept (l : Lane) (m : Bytes) (off v : Nat) :
    (l.w m).allow (.acc ⟨l.chunk off 8,.read .weak .ret (.num v)⟩) = true ∧
    (l.w m).allow (.acc ⟨l.chunk off 8,.write .weak v⟩) = true := by
  simp [Lane.w,Mode.world,Dense.checkEvent,Lane.chunk,Lane.byte,Dense.checkLoad,Dense.checkByte,
    privatePlace,List.all_eq_true]

private theorem issueLoad {w : World} {ls : List Loc}
    (addr : r ptr = some base) (eq : base+off = x) (fit : x < B)
    (loc : w.e.elems (.sp .local) 8 1 x = some [ls])
    (bytes : readLE w.init w.m ls = some v)
    (ok : w.allow (.acc ⟨ls,.read .weak .ret (.num v)⟩) = true) (small : v < B) :
    Cycle w r (none,.ld .weak (.sp .local) 8 [d] (.disp ptr 64 off)) (put r d v) := by
  intro f rf fetch
  refine ⟨(f.set d v).adv,?_,rfl,?_⟩
  · change regs w (f.set d v) = _
    rw [setRF,rf]
  intro n
  have val := disp (w := w) (f := f) ((congrFun rf ptr).trans addr) eq fit
  unfold run
  rw [Checked.drive,List.getElem?_toArray,fetch]
  have issue : ∃ q, Replay.issue w.e w.init w.m f none
      (.ld .weak (.sp .local) 8 [d] (.disp ptr 64 off)) = some q ∧
      q.out = ⟨[[.acc ⟨ls,.read .weak .ret (.num v)⟩]],[]⟩ ∧
      q.next = (f.set d v).adv := by
    rw [Replay.issue]
    split
    · grind
    next p h =>
      have hp := Option.some.inj (h.symm.trans val)
      subst p
      simp only [List.length_cons,List.length_nil]
      split
      · grind
      next u h =>
        have hl := Option.some.inj (h.symm.trans loc)
        subst u
        have rem : v % 18446744073709551616 = v := Nat.mod_eq_of_lt small
        simp [bytes,Loaded,rem,Replay.Frame.load]
  obtain ⟨q,hq,hout,next⟩ := issue
  simp [hq,hout,next,ok,publish,event,bytes,done]

theorem bound (a : Mode) : 786432+a.bytes < B := by
  rcases a with ⟨t,b⟩; cases t <;> cases b <;> decide

theorem read {n j : Nat} {values : Nat → Nat}
    (addr : r ptr = some (786432+base)) (al : base%8 = 0) (room : base+8*n ≤ l.a.bytes)
    (live : l.resident m base n values) (hj : j < n) :
    Cycle (l.w m) r (none,.ld .weak (.sp .local) 8 [d] (.disp ptr 64 (↑(8*j))))
      (put r d (values j)) := by
  obtain ⟨small,bytes⟩ := live j hj
  have loc := word l m (a := base+8*j) (by omega) (by simp [Nat.add_mod,al])
  refine issueLoad (w := l.w m) addr (Nat.add_assoc _ _ _) (by have := bound l.a; omega)
    loc ?_ (accept l m _ _).1 small
  apply replay_read_bytes (k := 8) small
  rw [Lane.chunk,List.map_map]
  apply List.map_congr_left
  intro k hk
  change getByte _ m _ = _
  simp [getByte,bytes k (List.mem_range.mp hk)]

def load (ptr d : Nat) : Nat → Code
  | 0 => []
  | k+1 =>
    (none,.ld .weak (.sp .local) 8 [d] (.disp ptr 64 (↑(8*k)))) :: load ptr (d+1) k

theorem length (ptr d k : Nat) : (load ptr d k).length = k := by
  induction k generalizing d <;> simp_all [load]

theorem reverse {n k : Nat} {values : Nat → Nat}
    (addr : r ptr = some (786432+base)) (al : base%8 = 0) (room : base+8*n ≤ l.a.bytes)
    (live : l.resident m base n values) (low : ptr < d) (len : k ≤ n) :
    ∃ s, Block (l.w m) r (load ptr d k) s ∧ Below r s d ∧
      ∀ j < k, s (d+k-1-j) = some (values j) := by
  induction k generalizing d r with
  | zero => exact ⟨r,Block.nil,fun _ _ => rfl,by simp⟩
  | succ k ih =>
    have head := read (d := d) addr al room live len
    obtain ⟨s,tail,keep,rest⟩ := ih (r := put r d (values k)) (d := d+1)
      ((put_lt _ _ low).trans addr) (by omega) (by omega)
    refine ⟨s,Block.cons head tail,fun i h => (keep _ (by omega)).trans (put_lt _ _ h),?_⟩
    intro j hj
    by_cases eq : j = k
    · subst j
      rw [show d+k.succ-1-k = d by omega,keep d (by omega),put_same]
    rw [show d+k.succ-1-j = d+1+k-1-j by omega]
    exact rest j (by omega)

end Local
end ExpLUT.InitPTX
