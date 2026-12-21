import ExpLUT.StageMemory

/-! Synchronized publication for the one-CTA stage_mul probe. The read and
write conflict test uses the resolved locations of the certified traces.
A wait publishes all terminal stores in an arbitrary lane order. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-- Publish the lane stores at stride eight in the given order. -/
def publishWords (m : ByteMemory) (a : Nat) (v : Nat → Nat) (order : List Nat) :=
  order.foldl (fun u i => storeWord u (a+8*i) (v i)) m

theorem publishWords_perm {s t : List Nat} (h : s.Perm t) (m : ByteMemory)
    (a : Nat) (v : Nat → Nat) : publishWords m a v s = publishWords m a v t := by
  unfold publishWords
  induction h generalizing m with
  | nil => rfl
  | cons i _ ih => exact ih (storeWord m (a+8*i) (v i))
  | swap i j s =>
    have comm : storeWord (storeWord m (a+8*j) (v j)) (a+8*i) (v i) =
        storeWord (storeWord m (a+8*i) (v i)) (a+8*j) (v j) := by
      by_cases he : i = j
      · rw [he]
      funext k
      unfold storeWord
      split_ifs <;> first | rfl | omega
    simp only [List.foldl_cons, comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ m).trans (ih₂ m)

theorem publishWords_array {s : List Nat} {n : Nat} (h : s.Perm (List.range n))
    (m : ByteMemory) (a : Nat) (v : Nat → Nat) (hv : ∀ i < n, v i < B) :
    HoldsArray (publishWords m a v s) a n v ∧
    UnchangedOutside m (publishWords m a v s) a n := by
  rw [publishWords_perm h]
  clear h
  induction n with
  | zero => exact ⟨fun _ hi => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨old,frame⟩ := ih (fun i hi => hv i (by omega))
    unfold publishWords at *
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    constructor
    · intro i hi
      by_cases he : i = n
      · subst i
        exact storeWord_holds _ _ _ (hv n hi)
      obtain ⟨fit,bytes⟩ := old i (by omega)
      refine ⟨fit, fun j hj => ?_⟩
      rw [storeWord_frame _ _ _ _ (by omega), bytes j hj]
    · intro k hk
      rw [storeWord_frame _ _ _ _ (by omega), frame k (by omega)]

theorem heapApart {r : Arena} {p q : Nat} (hp : r.base ≤ p) (hq : r.base ≤ q)
    (sep : p+8 ≤ q ∨ q+8 ≤ p) : ∀ z ∈ heapWord r p, z ∉ heapWord r q := by
  intro z hz hz'
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp hz'
  have := List.mem_range.mp hi
  have := List.mem_range.mp hj
  cases Loc.heap.inj eq
  omega

/-- Locations used by the read records of the multiplication trace. -/
def mulReadLocs (e : E) : Access → List Loc
  | .read sp k p _ => locations e sp k p
  | _ => []

private theorem paramApart (r : Arena) (m : ByteMemory) (n a b c q i : Nat)
    (x : Access) (hx : x ∈ params [a,b,c,q]) (k : Nat) :
    Loc.heap 0 k ∉ mulReadLocs ((mulLaunch r m n a b c q).env mulKernel 0 i) x := by
  have eq (addr : Nat) :
      locations ((mulLaunch r m n a b c q).env mulKernel 0 i) (.sp .param) 8 addr =
      locations ((mulLaunch ⟨1,8,by decide⟩ (fun _ => none) 1 0 0 0 0).env mulKernel 0 0)
        (.sp .param) 8 addr := by
    unfold locations Env.elems
    rfl
  change x ∈ [Access.read (.sp .param) 8 262144 a, .read (.sp .param) 8 524288 b,
    .read (.sp .param) 8 786432 c, .read (.sp .param) 8 1048576 q] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · rw [mulReadLocs, eq]
    change Loc.heap 0 k ∉ (List.range 8).map (Loc.byte "stage_mul_param_0" none)
    simp
  · rw [mulReadLocs, eq]
    change Loc.heap 0 k ∉ (List.range 8).map (Loc.byte "stage_mul_param_1" none)
    simp
  · rw [mulReadLocs, eq]
    change Loc.heap 0 k ∉ (List.range 8).map (Loc.byte "stage_mul_param_2" none)
    simp
  · rw [mulReadLocs, eq]
    change Loc.heap 0 k ∉ (List.range 8).map (Loc.byte "stage_mul_param_3" none)
    simp

private theorem globalLocs {r : Arena} (m : ByteMemory) {n i p : Nat} (a b c q v : Nat)
    (hn : n ≤ 1024) (hi : i < n) (hp : r.Buffer p n) :
    mulReadLocs ((mulLaunch r m n a b c q).env mulKernel 0 i) (laneRead p i v) =
      heapWord r (p+8*i) := by
  have := r.limit
  have := hp.2.2
  rw [laneRead,laneAddr_eq (by omega) (by omega),mulReadLocs,locations]
  have he := arena_elems m [a,b,c,q] (slot_buffer hp hi)
  have he' : ((mulLaunch r m n a b c q).env mulKernel 0 i).elems (.sp .global) 8 1 (p+8*i) =
      some [heapWord r (p+8*i)] := by
    unfold Env.elems at he ⊢
    exact he
  rw [he']
  rfl

/-- Each lane's eight stored bytes are disjoint from every other lane's
    eight stored bytes and all of that lane's reads, including parameters. -/
def MulDisjoint (r : Arena) (m : ByteMemory) (n a b c q : Nat) (x w : Nat → Nat) :=
  let l := mulLaunch r m n a b c q
  let dst := fun i => locations (l.env mulKernel 0 i) (.sp .global) 8 (a+8*i)
  ∀ i < n, ∀ j < n, i ≠ j → ∀ z ∈ dst i, z ∉ dst j ∧
    ∀ u ∈ mulReads a b c j (x j) (w j) q, z ∉ mulReadLocs (l.env mulKernel 0 j) u

theorem MulBlock.disjoint {r : Arena} {m : ByteMemory} {n a b c q : Nat} {x w : Nat → Nat}
    (run : MulBlock r m n a b c q x w) (hn : n ≤ 1024)
    (ha : r.Buffer a n) (hb : r.Buffer b n) (hc : r.Buffer c n)
    (hba : Separate b a n) (hca : Separate c a n) :
    MulDisjoint r m n a b c q x w := by
  intro i hi j hj hne z hz
  have dst (t : Nat) (ht : t < n) :
      locations ((mulLaunch r m n a b c q).env mulKernel 0 t) (.sp .global) 8 (a+8*t) =
        heapWord r (a+8*t) := by
    rw [locations, (run t ht).2.1]
    rfl
  dsimp only at hz ⊢
  rw [dst i hi] at hz
  rw [dst j hj]
  have ia := (slot_buffer ha hi).2.1
  have ja := (slot_buffer ha hj).2.1
  have jb := (slot_buffer hb hj).2.1
  have jc := (slot_buffer hc hj).2.1
  have other := heapApart ia ja (by omega) z hz
  refine ⟨other, ?_⟩
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hz
    exact paramApart r m n a b c q j u hu _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  unfold Separate at hba hca
  rcases hu with rfl|rfl|rfl
  · rw [globalLocs m _ _ _ _ _ hn hj ha]
    exact other
  · rw [globalLocs m _ _ _ _ _ hn hj hb]
    exact heapApart ia jb (by omega) z hz
  · rw [globalLocs m _ _ _ _ _ hn hj hc]
    exact heapApart ia jc (by omega) z hz

/-- A pending lane still reads its certified bytes if any subset of bytes
    in the other lanes' store footprints has already changed. -/
theorem MulBlock.stable {r : Arena} {m u : ByteMemory} {n a b c q i : Nat} {x w : Nat → Nat}
    (run : MulBlock r m n a b c q x w) (apart : MulDisjoint r m n a b c q x w)
    (hi : i < n) (changed : ∀ k, u k ≠ m k →
      ∃ j < n, j ≠ i ∧ a+8*j ≤ k ∧ k < a+8*j+8) :
    ∀ z ∈ mulReads a b c i (x i) (w i) q, laneInput (mulLaunch r u n a b c q) i z := by
  intro z hz
  have read := (run i hi).1 z hz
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
          by_contra h
          obtain ⟨j,hj,hne,hlo,hhi⟩ := changed _ h
          have mem : Loc.heap 0 t ∈ locations ((mulLaunch r m n a b c q).env mulKernel 0 j)
              (.sp .global) 8 (a+8*j) := by
            rw [locations,(run j hj).2.1]
            change Loc.heap 0 t ∈ heapWord r (a+8*j)
            exact List.mem_map.mpr ⟨r.base+t-(a+8*j),List.mem_range.mpr (by omega),
              congrArg (Loc.heap 0) (by omega)⟩
          apply (apart j hj i hi hne _ mem).2 _ hz
          rw [mulReadLocs,locations,he]
          exact hl
        change (match u (r.base+t) with | some n => Val.num n.val | none => Val.leftover) =
          (match m (r.base+t) with | some n => Val.num n.val | none => Val.leftover)
        rw [same]
    | byte _ place _ => cases place <;> rfl
    | _ => rfl
  | _ => contradiction

private theorem publishChanged {m : ByteMemory} {a k : Nat} {v : Nat → Nat} {s : List Nat}
    (h : publishWords m a v s k ≠ m k) :
    ∃ j ∈ s, a+8*j ≤ k ∧ k < a+8*j+8 := by
  induction s generalizing m with
  | nil => exact False.elim (h rfl)
  | cons i s ih =>
    by_cases hin : a+8*i ≤ k ∧ k < a+8*i+8
    · exact ⟨i,List.mem_cons_self,hin⟩
    obtain ⟨j,hj,inside⟩ := ih (m := storeWord m (a+8*i) (v i)) (by
      rw [storeWord_frame _ _ _ _ (by omega)]
      exact h)
    exact ⟨j,List.mem_cons_of_mem i hj,inside⟩

/-- Each read can be validated after a different set of completed stores.
    The observation is independent of their order and their values. -/
theorem MulBlock.pending {r : Arena} {m : ByteMemory} {n a b c q i : Nat} {x w : Nat → Nat}
    (run : MulBlock r m n a b c q x w) (apart : MulDisjoint r m n a b c q x w)
    (hi : i < n) (v : Nat → Nat) (s : List Nat) (hs : ∀ j ∈ s, j < n) (pending : i ∉ s) :
    ∀ z ∈ mulReads a b c i (x i) (w i) q,
      laneInput (mulLaunch r (publishWords m a v s) n a b c q) i z := by
  apply run.stable apart hi
  intro k h
  obtain ⟨j,hj,inside⟩ := publishChanged h
  exact ⟨j,hs _ hj,fun he => pending (he ▸ hj),inside⟩

private theorem mulAdmits {r : Arena} (m : ByteMemory) {n a b c q : Nat}
    (hn₀ : 0 < n) (hn : n ≤ 1024) (ha : r.Buffer a n)
    (hb : r.Buffer b n) (hc : r.Buffer c n) (hq : 2*q < B) :
    (mulLaunch r m n a b c q).Admits mulKernel := by
  refine ⟨by simp [mulLaunch,scalarLaunch], ⟨hn,by change 1 ≤ 1024; decide,by change 1 ≤ 64; decide⟩,
    rfl, ?_, ?_, ?_, ?_, .nil, ?_, ?_, rfl⟩
  · intro v x h
    have := r.limit
    have := ha.2.2
    have := hb.2.2
    have := hc.2.2
    simp [mulKernel,KDecoded.params,mulLayout,mulLaunch,scalarLaunch] at h
    rcases h with h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> change _ < B <;> omega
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

/-- Each stage can have its own factors, precomputation, and lane order. -/
structure MulPass where
  factors : Nat
  precomp : Nat
  w : Nat → Nat
  order : List Nat

def MulPass.ready (p : MulPass) (r : Arena) (m : ByteMemory) (n a q : Nat) :=
  r.Buffer p.factors n ∧ r.Buffer p.precomp n ∧
  Separate p.factors a n ∧ Separate p.precomp a n ∧
  HoldsArray m p.factors n p.w ∧ HoldsArray m p.precomp n (fun i => p.w i*B/q) ∧
  (∀ i < n, p.w i < q) ∧ p.order.Perm (List.range n)

def mulValues (q : Nat) (x : Nat → Nat) (p : MulPass) (i : Nat) := x i*p.w i%q

/-- Byte interpreter. The mathematical inputs are absent from the computation. -/
def mulWait (a q : Nat) (m : ByteMemory) (p : MulPass) :=
  publishWords m a (fun i => unpack m (a+8*i) 8 * unpack m (p.factors+8*i) 8 % q) p.order

/-- Every wait publishes exactly the stores ending the lanes' certified traces. -/
inductive MulChain (r : Arena) (n a q : Nat) :
    ByteMemory → (Nat → Nat) → List MulPass → ByteMemory → Prop
  | done {m x} : MulChain r n a q m x [] m
  | step {m u out x} {p : MulPass} {ps : List MulPass} :
      (mulLaunch r m n a p.factors p.precomp q).Admits mulKernel →
      MulBlock r m n a p.factors p.precomp q x p.w →
      MulDisjoint r m n a p.factors p.precomp q x p.w →
      p.order.Perm (List.range n) →
      u = publishWords m a (mulValues q x p) p.order →
      MulChain r n a q u (mulValues q x p) ps out →
      MulChain r n a q m x (p::ps) out

private theorem publishCongr (m : ByteMemory) (a : Nat) {v v' : Nat → Nat}
    (s : List Nat) (eq : ∀ i ∈ s, v i = v' i) :
    publishWords m a v s = publishWords m a v' s := by
  unfold publishWords
  induction s generalizing m with
  | nil => rfl
  | cons i s ih =>
    rw [List.foldl_cons, List.foldl_cons, eq i List.mem_cons_self]
    exact ih _ (fun j hj => eq j (List.mem_cons_of_mem i hj))

/-- Only initial bytes are required. All intermediate blocks read the
    published state of the preceding block, including their factor arrays. -/
theorem mul_pipeline {r : Arena} {m : ByteMemory} {n a q : Nat}
    {x : Nat → Nat} {ps : List MulPass}
    (hn₀ : 0 < n) (hn : n ≤ 1024) (ha : r.Buffer a n) (hq : 2*q < B)
    (hx : HoldsArray m a n x) (can : ∀ i < n, x i < q)
    (ready : ∀ p ∈ ps, p.ready r m n a q) :
    let out := ps.foldl (mulWait a q) m
    MulChain r n a q m x ps out ∧
    HoldsArray out a n (ps.foldl (mulValues q) x) ∧ UnchangedOutside m out a n := by
  induction ps generalizing x m with
  | nil => exact ⟨.done, hx, fun _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨hb,hc,hba,hca,hw,ht,hwq,perm⟩ := ready p List.mem_cons_self
    have run := mul_block hn ha hb hc hx hw ht hq (fun i hi => ⟨can i hi, hwq i hi⟩)
    have pos : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) (can 0 hn₀)
    have small (i : Nat) : mulValues q x p i < q := Nat.mod_lt _ pos
    have eq : mulWait a q m p = publishWords m a (mulValues q x p) p.order := by
      apply publishCongr
      intro i hi
      have bound := List.mem_range.mp (perm.mem_iff.mp hi)
      rw [(hx i bound).unpack_eq, (hw i bound).unpack_eq]
      rfl
    have mid : HoldsArray (mulWait a q m p) a n (mulValues q x p) ∧
        UnchangedOutside m (mulWait a q m p) a n := by
      rw [eq]
      exact publishWords_array perm _ _ _ (fun i _ => (small i).trans (by omega))
    obtain ⟨next,out,frame⟩ := ih mid.1 (fun i _ => small i) (by
      intro t ht'
      obtain ⟨b,c,ba,ca,w,v,rest⟩ := ready t (List.mem_cons_of_mem p ht')
      exact ⟨b,c,ba,ca,w.frame ba mid.2,v.frame ca mid.2,rest⟩)
    refine ⟨.step (mulAdmits m hn₀ hn ha hb hc hq) run
      (run.disjoint hn ha hb hc hba hca) perm eq next, out, ?_⟩
    exact fun k hk => (frame k hk).trans (mid.2 k hk)

/-- An initial sequence of scalar gather launches and waits feeds the whole
    multiplication pipeline. Readback uses only the final bytes. -/
theorem aut_mul_pipeline {r : Arena} {m : ByteMemory} {src a k e q : Nat}
    {f : Nat → Nat} {ps : List MulPass}
    (hs : r.Buffer src (2^e)) (ha : r.Buffer a (2^e)) (sep : Separate src a (2^e))
    (he : e ≤ 10) (hk : k < 2*2^e) (hq : 2*q < B)
    (input : HoldsArray m src (2^e) f) (can : ∀ i < 2^e, f i < q)
    (ready : ∀ p ∈ ps, p.ready r m (2^e) a q) :
    ∃ u out, Gather r a src k e m (2^e) u ∧
      ((probeJobs a src k e (2^e)).flatMap emit).foldlM (advanceWith probeRun) (.ready m) =
        some (.ready u) ∧
      MulChain r (2^e) a q u (gatherValues f k e) ps out ∧
      out = ps.foldl (mulWait a q) u ∧
      (∀ i < 2^e, unpack out (a+8*i) 8 = ps.foldl (mulValues q) (gatherValues f k e) i) ∧
      UnchangedOutside m out a (2^e) := by
  obtain ⟨u,run,mid,frame⟩ := aut_gather ha hs sep (by omega) hk input
  have hn : 2^e ≤ 1024 := Nat.pow_le_pow_right (by decide : 0 < 2) he
  obtain ⟨chain,output,keep⟩ := mul_pipeline (ps := ps) (Nat.two_pow_pos e) hn ha hq mid
    (fun i _ => can _ (sourceSlot_lt i e k)) (by
      intro t ht
      obtain ⟨b,c,ba,ca,w,v,rest⟩ := ready t ht
      exact ⟨b,c,ba,ca,w.frame ba frame,v.frame ca frame,rest⟩)
  refine ⟨u,_,run,?_,chain,rfl,fun i hi => (output i hi).unpack_eq,
    fun j hj => (keep j hj).trans (frame j hj)⟩
  rw [serial_effect,run.run hs]

#print axioms aut_mul_pipeline
#print axioms heapApart
#print axioms publishWords_perm
#print axioms publishWords_array
#print axioms MulBlock.disjoint
#print axioms MulBlock.stable
#print axioms MulBlock.pending
#print axioms mul_pipeline
end ExpLUT
