import ExpLUT.Publication

/-! Synchronized one-CTA stage_aut and stage_dc launches. Read footprints
include the actual parameter slots. A DC lane owns its in-place data word
and shares a separate remainder array. Gather lanes can share any source. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def stageAutLayout : Vars := ⟨[
  ⟨"stage_aut_param_0", .param, 262144, 8, 8, []⟩,
  ⟨"stage_aut_param_1", .param, 524288, 8, 8, []⟩,
  ⟨"stage_aut_param_2", .param, 786432, 8, 8, []⟩,
  ⟨"stage_aut_param_3", .param, 1048576, 4, 4, []⟩]⟩

def stageDcLayout : Vars := ⟨[
  ⟨"stage_dc_param_0", .param, 262144, 8, 8, []⟩,
  ⟨"stage_dc_param_1", .param, 524288, 8, 8, []⟩,
  ⟨"stage_dc_param_2", .param, 786432, 8, 8, []⟩,
  ⟨"stage_dc_param_3", .param, 1048576, 8, 8, []⟩,
  ⟨"stage_dc_param_4", .param, 1310720, 8, 8, []⟩,
  ⟨"stage_dc_param_5", .param, 1572864, 8, 8, []⟩]⟩

def stageKernel (dropTower : Bool) : KDecoded :=
  { body := if dropTower then stageDcBody else stageAutBody, sregs := [.tid .x],
    V := if dropTower then stageDcLayout else stageAutLayout, ext := none,
    dirs := [], peers := false, paired := false, warned := {} }

def stageLaunch (r : Arena) (m : ByteMemory) (n : Nat) (args : List Nat) : KLaunch :=
  { scalarLaunch r m args with block := (n,1,1) }

def StageInput (l : KLaunch) (d : KDecoded) (i : Nat) : Access → Prop
  | .read sp k p v =>
    v < 2^(8*k) ∧ ∃ ls, (l.env d 0 i).elems sp k 1 p = some [ls] ∧
      ls.map (l.init d) = (List.range k).map fun j => Val.num (byteOf v j).val
  | _ => False

/-- A read and its separation from all other lanes' destination bytes. -/
def StageRead (r : Arena) (l : KLaunch) (d : KDecoded) (n a i : Nat) (u : Access) :=
  StageInput l d i u ∧ ∀ j < n, j ≠ i → ∀ z ∈ heapWord r (a+8*j),
    z ∉ mulReadLocs (l.env d 0 i) u

structure StageBlock (r : Arena) (m : ByteMemory) (n a : Nat) (args : List Nat)
    (dropTower : Bool) (reads : Nat → List Access) (out : Nat → Nat) : Prop where
  admitted : (stageLaunch r m n args).Admits (stageKernel dropTower)
  resolved : ∀ i < n, ((stageLaunch r m n args).env (stageKernel dropTower) 0 i).elems
    (.sp .global) 8 1 (a+8*i) = some [heapWord r (a+8*i)]
  inputs : ∀ i < n, ∀ u ∈ reads i,
    StageRead r (stageLaunch r m n args) (stageKernel dropTower) n a i u
  disjoint : ∀ i < n, ∀ j < n, i ≠ j → ∀ z ∈ heapWord r (a+8*i), z ∉ heapWord r (a+8*j)
  progress : ∀ i < n, let e := (stageLaunch r m n args).env (stageKernel dropTower) 0 i
    Progress e e.start (reads i ++ [.write (a+8*i) (out i)])
  fits : ∀ i < n, out i < B

private theorem resolveStage {r : Arena} {a : Nat} (m : ByteMemory) (n i : Nat) (args : List Nat)
    (dropTower : Bool) (ha : r.Buffer a 1) :
    ((stageLaunch r m n args).env (stageKernel dropTower) 0 i).elems
      (.sp .global) 8 1 a = some [heapWord r a] := by
  have he := arena_elems m args ha
  unfold Env.elems at he ⊢
  cases dropTower <;> exact he

private theorem stageGlobal {r : Arena} {m : ByteMemory} {n a p v : Nat} (args : List Nat)
    (dropTower : Bool) (i : Nat) (ha : r.Buffer a n) (hp : r.Buffer p 1) (hv : HoldsWord m p v)
    (sep : ∀ j < n, j ≠ i → a+8*j+8 ≤ p ∨ p+8 ≤ a+8*j) :
    StageRead r (stageLaunch r m n args) (stageKernel dropTower) n a i
      (.read (.sp .global) 8 p v) := by
  have he := resolveStage m n i args dropTower hp
  refine ⟨⟨hv.1,_,he,?_⟩,?_⟩
  · obtain ⟨_,ls,heq,bytes⟩ := arena_read args hp hv
    rw [arena_elems m args hp] at heq
    cases heq
    exact bytes
  · intro j hj hne z hz
    rw [mulReadLocs,locations,he]
    exact heapApart (slot_buffer ha hj).2.1 hp.2.1 (sep j hj hne) z hz

private theorem stageParam {r : Arena} {l : KLaunch} {d : KDecoded} {n a i k addr v : Nat}
    (name : String) (fit : v < 2^(8*k))
    (he : (l.env d 0 i).elems (.sp .param) k 1 addr =
      some [(List.range k).map (Loc.byte name none)])
    (bytes : ((List.range k).map (Loc.byte name none)).map (l.init d) =
      (List.range k).map fun j => Val.num (byteOf v j).val) :
    StageRead r l d n a i (.read (.sp .param) k addr v) := by
  refine ⟨⟨fit,_,he,bytes⟩,?_⟩
  intro j _ _ z hz
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
  rw [mulReadLocs,locations,he]
  simp

private theorem paramsAt (r : Arena) (m : ByteMemory) (n i : Nat)
    (args : List Nat) (dropTower : Bool) (k addr : Nat) :
    ((stageLaunch r m n args).env (stageKernel dropTower) 0 i).elems (.sp .param) k 1 addr =
      ((stageLaunch ⟨1,8,by decide⟩ (fun _ => none) 1 []).env (stageKernel dropTower) 0 0).elems
        (.sp .param) k 1 addr := by
  unfold Env.elems
  cases dropTower <;> rfl

private theorem certifyBlock {r : Arena} {m : ByteMemory} {n a : Nat} {args : List Nat}
    {dropTower : Bool} {reads : Nat → List Access} {out : Nat → Nat}
    (ha : r.Buffer a n) (admitted : (stageLaunch r m n args).Admits (stageKernel dropTower))
    (inputs : ∀ i < n, ∀ u ∈ reads i,
      StageRead r (stageLaunch r m n args) (stageKernel dropTower) n a i u)
    (steps : ∀ i < n, LaneRefines (stageKernel dropTower).body i
      (reads i ++ [.write (a+8*i) (out i)]))
    (fits : ∀ i < n, out i < B) :
    StageBlock r m n a args dropTower reads out := by
  refine ⟨admitted,fun i hi => resolveStage m n i args dropTower (slot_buffer ha hi),inputs,
    ?_,?_,fits⟩
  · intro i hi j hj ne
    exact heapApart (slot_buffer ha hi).2.1 (slot_buffer ha hj).2.1 (by omega)
  · intro i hi
    apply (steps i hi).launch _ _ rfl rfl hi
    intro u hu
    rcases List.mem_append.mp hu with h|h
    · have input := (inputs i hi u h).1
      cases u with
      | read => obtain ⟨fit,ls,he,_⟩ := input; exact ⟨fit,ls,he⟩
      | _ => contradiction
    rw [List.mem_singleton.mp h]
    exact ⟨_,resolveStage m n i args dropTower (slot_buffer ha hi)⟩

/-- A pending read remains valid when any subset of the other lanes'
    store bytes have changed, independently of their order and values. -/
theorem StageBlock.stable {r : Arena} {m u : ByteMemory} {n a i : Nat} {args : List Nat}
    {dropTower : Bool} {reads : Nat → List Access} {out : Nat → Nat}
    (run : StageBlock r m n a args dropTower reads out)
    (hi : i < n) (changed : ∀ k, u k ≠ m k →
      ∃ j < n, j ≠ i ∧ a+8*j ≤ k ∧ k < a+8*j+8) :
    ∀ z ∈ reads i, StageInput (stageLaunch r u n args) (stageKernel dropTower) i z := by
  intro z hz
  obtain ⟨read,apart⟩ := run.inputs i hi z hz
  cases z with
  | read sp width addr v =>
    obtain ⟨fit,ls,he,bytes⟩ := read
    refine ⟨fit,ls,?_,?_⟩
    · unfold Env.elems at he ⊢
      exact he
    rw [← bytes]
    apply List.map_congr_left
    intro l hl
    cases l with
    | heap k t =>
      cases k with
      | succ k => rfl
      | zero =>
        have same : u (r.base+t) = m (r.base+t) := by
          by_contra ne
          obtain ⟨j,hj,hne,hlo,hhi⟩ := changed _ ne
          have mem : Loc.heap 0 t ∈ heapWord r (a+8*j) :=
            List.mem_map.mpr ⟨r.base+t-(a+8*j),List.mem_range.mpr (by omega),
              congrArg (Loc.heap 0) (by omega)⟩
          apply apart j hj hne _ mem
          rw [mulReadLocs,locations,he]
          exact hl
        change (match u (r.base+t) with | some n => Val.num n.val | none => Val.leftover) =
          (match m (r.base+t) with | some n => Val.num n.val | none => Val.leftover)
        rw [same]
    | byte _ place _ => cases place <;> rfl
    | _ => rfl
  | _ => contradiction

theorem StageBlock.wait {r : Arena} {m : ByteMemory} {n a : Nat} {args : List Nat}
    {dropTower : Bool} {reads : Nat → List Access} {out : Nat → Nat}
    (run : StageBlock r m n a args dropTower reads out)
    {order : List Nat} (perm : order.Perm (List.range n)) :
    HoldsArray (publishWords m a out order) a n out ∧
      UnchangedOutside m (publishWords m a out order) a n :=
  publishWords_array perm m a out run.fits

def autStageParams (a b k e : Nat) := params [a,b,k] ++ [Access.read (.sp .param) 4 1048576 e]

private theorem autStageArgs (r : Arena) (m : ByteMemory) {n a b k e : Nat}
    (hn₀ : 0 < n) (hn : n ≤ 1024)
    (ha : a < B) (hb : b < B) (hk : k < B) (he : e < 2^32) :
    (stageLaunch r m n [a,b,k,e]).Admits (stageKernel false) ∧
    ∀ i, ∀ x ∈ autStageParams a b k e,
      StageRead r (stageLaunch r m n [a,b,k,e]) (stageKernel false) n a i x := by
  refine ⟨⟨by simp [stageLaunch,scalarLaunch], ⟨hn,by change 1 ≤ 1024; decide,by change 1 ≤ 64; decide⟩,
    rfl, ?_, ?_, ?_, ?_, .nil, ?_, ?_, rfl⟩,?_⟩
  · intro v x h
    simp [stageKernel,KDecoded.params,stageAutLayout,stageLaunch,scalarLaunch] at h
    rcases h with h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h
    · exact ha
    · exact hb
    · exact hk
    · exact he
  · intro v h
    rw [List.mem_singleton.mp h]
    exact r.limit
  · intro i j v w hi hj hne
    have hi' : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
    have hj' : j < 1 := (List.getElem?_eq_some_iff.mp hj).1
    omega
  · intro _ _ c t n _ _
    rw [Vars.locateIn_generic]
    split_ifs <;> rfl
  · intro _ h
    exact False.elim (List.not_mem_nil h)
  · change (PTX.checkLaunchDirectives [] ⟨(1,1,1),(n,1,1),some (1,1,1)⟩).toOption = _
    simp only [PTX.checkLaunchDirectives, PTX.vol, Nat.mul_one, beq_iff_eq, hn₀.ne', ite_false]
    rfl
  intro i x hx
  change x ∈ [Access.read (.sp .param) 8 262144 a,
    .read (.sp .param) 8 524288 b,
    .read (.sp .param) 8 786432 k,
    .read (.sp .param) 4 1048576 e] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact stageParam "stage_aut_param_0" ha (by rw [paramsAt]; decide +kernel) rfl
  · exact stageParam "stage_aut_param_1" hb (by rw [paramsAt]; decide +kernel) rfl
  · exact stageParam "stage_aut_param_2" hk (by rw [paramsAt]; decide +kernel) rfl
  · exact stageParam "stage_aut_param_3" he (by rw [paramsAt]; decide +kernel) rfl

def dcStageParams (a b d q w f : Nat) := params [a,b,d,q,w,f]

private theorem dcStageArgs (r : Arena) (m : ByteMemory) {n a b d q w f : Nat}
    (hn₀ : 0 < n) (hn : n ≤ 1024)
    (ha : a < B) (hb : b < B) (hd : d < B) (hq : q < B) (hw : w < B) (hf : f < B) :
    (stageLaunch r m n [a,b,d,q,w,f]).Admits (stageKernel true) ∧
    ∀ i, ∀ x ∈ dcStageParams a b d q w f,
      StageRead r (stageLaunch r m n [a,b,d,q,w,f]) (stageKernel true) n a i x := by
  refine ⟨⟨by simp [stageLaunch,scalarLaunch], ⟨hn,by change 1 ≤ 1024; decide,by change 1 ≤ 64; decide⟩,
    rfl, ?_, ?_, ?_, ?_, .nil, ?_, ?_, rfl⟩,?_⟩
  · intro v x h
    simp [stageKernel,KDecoded.params,stageDcLayout,stageLaunch,scalarLaunch] at h
    rcases h with h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h
    · exact ha
    · exact hb
    · exact hd
    · exact hq
    · exact hw
    · exact hf
  · intro v h
    rw [List.mem_singleton.mp h]
    exact r.limit
  · intro i j v w hi hj hne
    have hi' : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
    have hj' : j < 1 := (List.getElem?_eq_some_iff.mp hj).1
    omega
  · intro _ _ c t n _ _
    rw [Vars.locateIn_generic]
    split_ifs <;> rfl
  · intro _ h
    exact False.elim (List.not_mem_nil h)
  · change (PTX.checkLaunchDirectives [] ⟨(1,1,1),(n,1,1),some (1,1,1)⟩).toOption = _
    simp only [PTX.checkLaunchDirectives, PTX.vol, Nat.mul_one, beq_iff_eq, hn₀.ne', ite_false]
    rfl
  intro i x hx
  change x ∈ [Access.read (.sp .param) 8 262144 a,
    .read (.sp .param) 8 524288 b,
    .read (.sp .param) 8 786432 d,
    .read (.sp .param) 8 1048576 q,
    .read (.sp .param) 8 1310720 w,
    .read (.sp .param) 8 1572864 f] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact stageParam "stage_dc_param_0" ha (by rw [paramsAt]; decide +kernel) rfl
  · exact stageParam "stage_dc_param_1" hb (by rw [paramsAt]; decide +kernel) rfl
  · exact stageParam "stage_dc_param_2" hd (by rw [paramsAt]; decide +kernel) rfl
  · exact stageParam "stage_dc_param_3" hq (by rw [paramsAt]; decide +kernel) rfl
  · exact stageParam "stage_dc_param_4" hw (by rw [paramsAt]; decide +kernel) rfl
  · exact stageParam "stage_dc_param_5" hf (by rw [paramsAt]; decide +kernel) rfl

def autStageReads (a b k e : Nat) (x : Nat → Nat) (i : Nat) :=
  autStageParams a b k e ++ [.read (.sp .global) 8 (b+8*sourceSlot i (2^e) k) (gatherValues x k e i)]

def dcStageReads (a b d q w : Nat) (x y : Nat → Nat) (i : Nat) :=
  dcStageParams a b d q w (w*B/q) ++ [.read (.sp .global) 8 (a+8*i) (x i),
    .read (.sp .global) 8 (b+8*i) (y i)]

def dcValues (d q : Nat) (z : Nat → Int) (i : Nat) :=
  (nearest d (z i) % q).toNat

theorem aut_stage_block {r : Arena} {m : ByteMemory} {a b k e : Nat} {x : Nat → Nat}
    (ha : r.Buffer a (2^e)) (hb : r.Buffer b (2^e)) (sep : Separate a b (2^e))
    (he : e ≤ 10) (hk : k < 2*2^e) (hx : HoldsArray m b (2^e) x) :
    StageBlock r m (2^e) a [a,b,k,e] false (autStageReads a b k e x) (gatherValues x k e) := by
  have hn : 2^e ≤ 1024 := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have pos := Nat.two_pow_pos e
  have lim := r.limit
  have la := ha.2.2
  have lb := hb.2.2
  obtain ⟨adm,args⟩ := autStageArgs r m (a := a) (b := b) (k := k) (e := e) pos hn
    (by omega) (by omega) (by omega) (by omega)
  have fit (i : Nat) : gatherValues x k e i < B := (hx _ (sourceSlot_lt i e k)).1
  refine certifyBlock ha adm ?_ ?_ (fun i _ => fit i)
  · intro i hi u hu
    rcases List.mem_append.mp hu with h|h
    · exact args i u h
    rw [List.mem_singleton.mp h]
    have hs := sourceSlot_lt i e k
    exact stageGlobal _ _ i ha (slot_buffer hb hs) (hx _ hs)
      (by intro j hj _; unfold Separate at sep; omega)
  intro i hi
  have hs := sourceSlot_lt i e k
  have proof := stage_aut a b i k e (gatherValues x k e i) (by omega) (by omega) hk
  rw [atSlot_eq (by omega),laneWrite,laneAddr_eq (by omega) (by omega),Nat.mod_eq_of_lt (fit i)] at proof
  simp only [autStageReads,autStageParams,List.append_assoc,List.cons_append,List.nil_append]
  exact proof

theorem dc_stage_block {r : Arena} {m : ByteMemory} {n a b d q w : Nat}
    {x y : Nat → Nat} {z : Nat → Int}
    (hn₀ : 0 < n) (hn : n ≤ 1024) (ha : r.Buffer a n) (hb : r.Buffer b n)
    (sep : Separate a b n) (hx : HoldsArray m a n x) (hy : HoldsArray m b n y)
    (hq : 2*q < B) (hd : Odd d) (hd' : d < B) (hw : w < q) (inv : d*w ≡ 1 [MOD q])
    (res : ∀ i < n, x i < q ∧ (x i : Int) ≡ z i [ZMOD (q : Int)] ∧ (y i : Int) = z i % d) :
    StageBlock r m n a [a,b,d,q,w,w*B/q] true (dcStageReads a b d q w x y) (dcValues d q z) := by
  have lim := r.limit
  have la := ha.2.2
  have lb := hb.2.2
  have hf : w*B/q < B := (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr (by
    rw [Nat.mul_comm B]; exact Nat.mul_lt_mul_of_pos_right hw (by decide))
  obtain ⟨adm,args⟩ := dcStageArgs r m (a := a) (b := b) (q := q) hn₀ hn (by omega) (by omega)
    hd' (by omega) (by omega : w < B) hf
  have fit (i : Nat) : dcValues d q z i < B := by
    have := Int.emod_lt_of_pos (nearest d (z i)) (by omega : (0:Int) < q)
    unfold dcValues
    omega
  refine certifyBlock ha adm ?_ ?_ (fun i _ => fit i)
  · intro i hi u hu
    rcases List.mem_append.mp hu with h|h
    · exact args i u h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact stageGlobal _ _ i ha (slot_buffer ha hi) (hx i hi)
        (by intro j hj ne; omega)
    · exact stageGlobal _ _ i ha (slot_buffer hb hi) (hy i hi)
        (by intro j hj _; unfold Separate at sep; omega)
  intro i hi
  obtain ⟨can,xz,yz⟩ := res i hi
  have proof := stage_dc a b i _ _ d q w (z i) can hq hd hd' xz yz hw inv
  rw [laneRead,laneRead,laneWrite,laneAddr_eq (p := a) (by omega) (by omega),
    laneAddr_eq (p := b) (by omega) (by omega),
    Nat.mod_eq_of_lt (show (nearest d (z i) % q).toNat < B from fit i)] at proof
  simp only [dcStageReads,dcStageParams,List.append_assoc,List.cons_append,List.nil_append]
  exact proof

def autStageWait (a b k e : Nat) (m : ByteMemory) (order : List Nat) : ByteMemory :=
  publishWords m a (fun i => unpack m (b+8*sourceSlot i (2^e) k) 8) order

private theorem publishSame (m : ByteMemory) (a : Nat) {x y : Nat → Nat}
    (order : List Nat) (h : ∀ i ∈ order, x i = y i) :
    publishWords m a x order = publishWords m a y order := by
  unfold publishWords
  induction order generalizing m with
  | nil => rfl
  | cons i order ih =>
    rw [List.foldl_cons,List.foldl_cons,h i List.mem_cons_self]
    exact ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem aut_stage_wait {r : Arena} {m : ByteMemory} {a b k e : Nat} {x : Nat → Nat}
    {order : List Nat} (perm : order.Perm (List.range (2^e)))
    (ha : r.Buffer a (2^e)) (hb : r.Buffer b (2^e)) (sep : Separate a b (2^e))
    (he : e ≤ 10) (hk : k < 2*2^e) (hx : HoldsArray m b (2^e) x) :
    let out := autStageWait a b k e m order
    StageBlock r m (2^e) a [a,b,k,e] false (autStageReads a b k e x) (gatherValues x k e) ∧
      HoldsArray out a (2^e) (gatherValues x k e) ∧ UnchangedOutside m out a (2^e) := by
  have run := aut_stage_block ha hb sep he hk hx
  have eq : autStageWait a b k e m order = publishWords m a (gatherValues x k e) order :=
    publishSame _ _ _ (fun i _ => (hx _ (sourceSlot_lt i e k)).unpack_eq)
  simp only [eq]
  exact ⟨run,run.wait perm⟩

/-- One divisor, its modular inverse, a pointer to the separate residue array,
    and the order in which this pass's stores become visible at the wait. -/
structure DCPass where
  divisor : Nat
  inverse : Nat
  remainder : Nat
  order : List Nat

def residueArray (q : Nat) (z : Nat → Int) (i : Nat) := (z i % q).toNat
def dcRound (z : Nat → Int) (p : DCPass) (i : Nat) := nearest p.divisor (z i)

def DCPass.ready (p : DCPass) (r : Arena) (m : ByteMemory) (n a q : Nat)
    (z : Nat → Int) : Prop :=
  Odd p.divisor ∧ p.divisor < B ∧ p.inverse < q ∧ p.divisor*p.inverse ≡ 1 [MOD q] ∧
  r.Buffer p.remainder n ∧ Separate a p.remainder n ∧
  HoldsArray m p.remainder n (residueArray p.divisor z) ∧ p.order.Perm (List.range n)

/-- Only the immutable remainder arrays are required in the initial memory.
    The main data array is written and read back at every pass. -/
def DCReady (r : Arena) (m : ByteMemory) (n a q : Nat) (z : Nat → Int) : List DCPass → Prop
  | [] => True
  | p :: ps => p.ready r m n a q z ∧ DCReady r m n a q (dcRound z p) ps

private theorem dcFrame {r : Arena} {m u : ByteMemory} {n a q : Nat}
    {z : Nat → Int} {ps : List DCPass} (ready : DCReady r m n a q z ps)
    (frame : UnchangedOutside m u a n) : DCReady r u n a q z ps := by
  induction ps generalizing z with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨⟨hd,hb,hw,inv,buf,sep,hy,perm⟩,rest⟩ := ready
    exact ⟨⟨hd,hb,hw,inv,buf,sep,hy.frame (Or.symm sep) frame,perm⟩,ih rest⟩

/-- The bytes of the two operands drive the same ALU operations as the PTX. -/
def dcStageWait (a q : Nat) (m : ByteMemory) (p : DCPass) : ByteMemory :=
  publishWords m a (fun i =>
    shoup (dcInput (unpack m (a+8*i) 8) (unpack m (p.remainder+8*i) 8) p.divisor q)
      p.inverse (p.inverse*B/q) q) p.order

def DCBlock (r : Arena) (m : ByteMemory) (n a q : Nat) (z : Nat → Int) (p : DCPass) :=
  StageBlock r m n a [a,p.remainder,p.divisor,q,p.inverse,p.inverse*B/q] true
    (dcStageReads a p.remainder p.divisor q p.inverse
      (residueArray q z) (residueArray p.divisor z)) (residueArray q (dcRound z p))

inductive DCChain (r : Arena) (n a q : Nat) :
    ByteMemory → (Nat → Int) → List DCPass → ByteMemory → Prop
  | done {m z} : DCChain r n a q m z [] m
  | step {m u out z p ps} :
      DCBlock r m n a q z p → p.order.Perm (List.range n) →
      u = publishWords m a (residueArray q (dcRound z p)) p.order →
      DCChain r n a q u (dcRound z p) ps out →
      DCChain r n a q m z (p::ps) out

private theorem residue_ok {q : Nat} (hq : 0 < q) (z : Nat → Int) (i : Nat) :
    residueArray q z i < q ∧ (residueArray q z i : Int) = z i % q := by
  have pos : (0:Int) < q := by omega
  have := Int.emod_nonneg (z i) pos.ne'
  have := Int.emod_lt_of_pos (z i) pos
  unfold residueArray
  omega

/-- A complete sequence of in-place centered drops, one active lane per
    coefficient. A pass has no input assumption about an intermediate heap. -/
theorem dc_stage_pipeline {r : Arena} {m : ByteMemory} {n a q : Nat}
    {z : Nat → Int} {ps : List DCPass}
    (hn₀ : 0 < n) (hn : n ≤ 1024) (ha : r.Buffer a n) (hq : 2*q < B)
    (hx : HoldsArray m a n (residueArray q z)) (ready : DCReady r m n a q z ps) :
    let out := ps.foldl (dcStageWait a q) m
    DCChain r n a q m z ps out ∧
      HoldsArray out a n (residueArray q (ps.foldl dcRound z)) ∧
      UnchangedOutside m out a n := by
  induction ps generalizing m z with
  | nil => exact ⟨.done,hx,fun _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨⟨hd,hb,hw,inv,buf,sep,hy,perm⟩,rest⟩ := ready
    have pos : 0 < q := by omega
    have congr (i : Nat) : (residueArray q z i : Int) ≡ z i [ZMOD (q : Int)] := by
      rw [(residue_ok pos z i).2]
      exact Int.mod_modEq _ _
    have run : DCBlock r m n a q z p :=
      dc_stage_block hn₀ hn ha buf sep hx hy hq hd hb hw inv
        (fun i _ => ⟨(residue_ok pos z i).1,congr i,(residue_ok hd.pos z i).2⟩)
    have eq : dcStageWait a q m p = publishWords m a (residueArray q (dcRound z p)) p.order := by
      apply publishSame
      intro i hi
      have bound := List.mem_range.mp (perm.mem_iff.mp hi)
      rw [(hx i bound).unpack_eq,(hy i bound).unpack_eq]
      exact dc_eq _ _ _ _ _ (z i) (residue_ok pos z i).1 hq hd hb (congr i)
        (residue_ok hd.pos z i).2 hw inv
    have mid : HoldsArray (dcStageWait a q m p) a n (residueArray q (dcRound z p)) ∧
        UnchangedOutside m (dcStageWait a q m p) a n := by
      rw [eq]
      exact StageBlock.wait run perm
    obtain ⟨next,output,frame⟩ := ih mid.1 (dcFrame rest mid.2)
    exact ⟨.step run perm eq next,output,fun k hk => (frame k hk).trans (mid.2 k hk)⟩

private theorem nearestPair {p d : Nat} (hp : 0 < p) (hd : Odd d) (z : Int) :
    nearest d (nearest p z) = nearest (p*d) z := by
  have hn : (p : Int) ≠ 0 := by omega
  have half : (p : Int)*d/2 = (p : Int)/2 + (p : Int)*((d : Int)/2) := by
    obtain ⟨u,rfl⟩ := hd
    push_cast
    rw [show (2*(u : Int)+1)/2 = u by omega,
      show (p : Int)*(2*(u : Int)+1) = p + 2*((p : Int)*u) by ring,
      Int.add_mul_ediv_left _ _ (by decide : (2 : Int) ≠ 0)]
  unfold nearest
  rw [Nat.cast_mul,half,← add_assoc,← Int.ediv_ediv_of_nonneg (Int.natCast_nonneg p),
    Int.add_mul_ediv_left _ _ hn]

/-- The sequence of odd tower drops equals one rounding by their product. -/
theorem dc_product {r : Arena} {m : ByteMemory} {n a q : Nat}
    {z : Nat → Int} {ps : List DCPass} (ready : DCReady r m n a q z ps) :
    Odd (ps.map DCPass.divisor).prod ∧
      ∀ i, ps.foldl dcRound z i = nearest (ps.map DCPass.divisor).prod (z i) := by
  induction ps generalizing z with
  | nil => simp [nearest]
  | cons p ps ih =>
    obtain ⟨param,rest⟩ := ready
    obtain ⟨odd,eq⟩ := ih rest
    have first := param.1
    simp only [List.map_cons,List.prod_cons,List.foldl_cons]
    exact ⟨first.mul odd,fun i => (eq i).trans (nearestPair first.pos odd (z i))⟩

/-- A full gather block publishes data directly to the first in-place drop.
    The composition starts with byte arrays and ends with memory readback. -/
theorem aut_dc_pipeline {r : Arena} {m : ByteMemory} {a b k e q : Nat}
    {z : Nat → Int} {ps : List DCPass} {order : List Nat}
    (perm : order.Perm (List.range (2^e)))
    (ha : r.Buffer a (2^e)) (hb : r.Buffer b (2^e)) (sep : Separate a b (2^e))
    (he : e ≤ 10) (hk : k < 2*2^e) (hq : 2*q < B)
    (hx : HoldsArray m b (2^e) (residueArray q z))
    (ready : DCReady r m (2^e) a q (fun i => z (sourceSlot i (2^e) k)) ps) :
    let shifted := fun i => z (sourceSlot i (2^e) k)
    let mid := autStageWait a b k e m order
    let out := ps.foldl (dcStageWait a q) mid
    StageBlock r m (2^e) a [a,b,k,e] false
      (autStageReads a b k e (residueArray q z)) (residueArray q shifted) ∧
    DCChain r (2^e) a q mid shifted ps out ∧
    (∀ i < 2^e, unpack out (a+8*i) 8 =
      (nearest (ps.map DCPass.divisor).prod (shifted i) % q).toNat) ∧
    UnchangedOutside m out a (2^e) := by
  obtain ⟨first,mid,keep⟩ := aut_stage_wait perm ha hb sep he hk hx
  have hn : 2^e ≤ 1024 := Nat.pow_le_pow_right (by decide : 0 < 2) he
  obtain ⟨chain,result,frame⟩ := dc_stage_pipeline (Nat.two_pow_pos e) hn ha hq
    (z := fun i => z (sourceSlot i (2^e) k)) mid (dcFrame ready keep)
  refine ⟨first,chain,?_,fun j hj => (frame j hj).trans (keep j hj)⟩
  intro i hi
  rw [(result i hi).unpack_eq,residueArray,(dc_product ready).2 i]

#print axioms StageBlock.stable
#print axioms StageBlock.wait
#print axioms aut_stage_block
#print axioms dc_stage_block
#print axioms aut_stage_wait
#print axioms dc_stage_pipeline
#print axioms dc_product
#print axioms aut_dc_pipeline
end ExpLUT
