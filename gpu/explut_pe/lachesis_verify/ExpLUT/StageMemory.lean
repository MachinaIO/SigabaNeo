import ExpLUT.Stage
import ExpLUT.Memory

namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem LaneRefines.launch {body i tr} (h : LaneRefines body i tr)
    (l : KLaunch) (d : KDecoded) (hd : d.body = body) (hs : d.sregs = [.tid .x])
    (hi : i < l.block.1) (ha : ∀ a ∈ tr, Access.backed (l.env d 0 i) a) :
    Progress (l.env d 0 i) (l.env d 0 i).start tr := by
  apply h _ hd rfl _ ha
  simp [KLaunch.env,threadEnv,hs,sregOf,coord,pos,Nat.mod_eq_of_lt hi]

def mulLayout : Vars := ⟨[
  ⟨"stage_mul_param_0", .param, 262144, 8, 8, []⟩,
  ⟨"stage_mul_param_1", .param, 524288, 8, 8, []⟩,
  ⟨"stage_mul_param_2", .param, 786432, 8, 8, []⟩,
  ⟨"stage_mul_param_3", .param, 1048576, 8, 8, []⟩]⟩

def mulKernel : KDecoded :=
  { body := stageMulBody, sregs := [.tid .x], V := mulLayout, ext := none,
    dirs := [], peers := false, paired := false, warned := {} }

def mulLaunch (r : Arena) (m : ByteMemory) (n a b c q : Nat) : KLaunch :=
  { scalarLaunch r m [a,b,c,q] with block := (n,1,1) }

def mulReads (a b c i x w q : Nat) := params [a,b,c,q] ++
  [laneRead a i x,laneRead b i w,laneRead c i (w*B/q)]

/-- The lane reads exactly these little-endian bytes of the initial snapshot. -/
def laneInput (l : KLaunch) (i : Nat) : Access → Prop
  | .read sp k p v =>
    v < 2^(8*k) ∧ ∃ ls, (l.env mulKernel 0 i).elems sp k 1 p = some [ls] ∧
      ls.map (l.init mulKernel) = (List.range k).map fun j => Val.num (byteOf v j).val
  | _ => False

private theorem paramsAt (r : Arena) (m : ByteMemory) (n a b c q i addr : Nat) :
    ((mulLaunch r m n a b c q).env mulKernel 0 i).elems (.sp .param) 8 1 addr =
      ((mulLaunch ⟨1,8,by decide⟩ (fun _ => none) 1 0 0 0 0).env mulKernel 0 0).elems
        (.sp .param) 8 1 addr := by
  unfold Env.elems
  rfl

private theorem mulArgs (r : Arena) (m : ByteMemory) (n i : Nat) {a b c q : Nat}
    (ha : a < B) (hb : b < B) (hc : c < B) (hq : q < B) :
    ∀ x ∈ params [a,b,c,q], laneInput (mulLaunch r m n a b c q) i x := by
  intro x hx
  change x ∈ [Access.read (.sp .param) 8 262144 a, .read (.sp .param) 8 524288 b,
    .read (.sp .param) 8 786432 c, .read (.sp .param) 8 1048576 q] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ⟨ha, (List.range 8).map (Loc.byte "stage_mul_param_0" none), by rw [paramsAt]; decide +kernel, rfl⟩
  · exact ⟨hb, (List.range 8).map (Loc.byte "stage_mul_param_1" none), by rw [paramsAt]; decide +kernel, rfl⟩
  · exact ⟨hc, (List.range 8).map (Loc.byte "stage_mul_param_2" none), by rw [paramsAt]; decide +kernel, rfl⟩
  · exact ⟨hq, (List.range 8).map (Loc.byte "stage_mul_param_3" none), by rw [paramsAt]; decide +kernel, rfl⟩

private theorem laneWord {r : Arena} {m : ByteMemory} {n i p v : Nat} (a b c q : Nat)
    (hn : n ≤ 1024) (hi : i < n) (hp : r.Buffer p n) (hv : HoldsWord m (p+8*i) v) :
    laneInput (mulLaunch r m n a b c q) i (laneRead p i v) ∧
    ((mulLaunch r m n a b c q).env mulKernel 0 i).elems (.sp .global) 8 1 (laneAddr p i) =
      some [heapWord r (p+8*i)] := by
  have hlim := r.limit
  have h := hp.2.2
  rw [laneRead,laneAddr_eq (by omega) (by omega)]
  have hs := slot_buffer hp hi
  have he := arena_elems m [a,b,c,q] hs
  have he' : ((mulLaunch r m n a b c q).env mulKernel 0 i).elems (.sp .global) 8 1 (p+8*i) =
      some [heapWord r (p+8*i)] := by
    unfold Env.elems at he ⊢
    exact he
  refine ⟨⟨hv.1,_,he',?_⟩,he'⟩
  obtain ⟨_,ls,heq,hval⟩ := arena_read [a,b,c,q] hs hv
  rw [he] at heq
  cases heq
  exact hval

/-- A full block of active threads. The inputs are resident arrays, not
    a family of hypothetical read records indexed by thread. -/
def MulBlock (r : Arena) (m : ByteMemory) (n a b c q : Nat) (x w : Nat → Nat) :=
  let l := mulLaunch r m n a b c q
  ∀ i < n, (∀ z ∈ mulReads a b c i (x i) (w i) q, laneInput l i z) ∧
    (l.env mulKernel 0 i).elems (.sp .global) 8 1 (a+8*i) = some [heapWord r (a+8*i)] ∧
    Progress (l.env mulKernel 0 i) (l.env mulKernel 0 i).start
      (mulReads a b c i (x i) (w i) q ++ [.write (a+8*i) (x i*w i%q)])

theorem mul_block {r : Arena} {m : ByteMemory} {n a b c q : Nat} {x w : Nat → Nat}
    (hn : n ≤ 1024) (ha : r.Buffer a n) (hb : r.Buffer b n) (hc : r.Buffer c n)
    (hx : HoldsArray m a n x) (hw : HoldsArray m b n w)
    (ht : HoldsArray m c n (fun i => w i*B/q))
    (hq : 2*q < B) (can : ∀ i < n, x i < q ∧ w i < q) :
    MulBlock r m n a b c q x w := by
  intro i hi
  have lim := r.limit
  have h := ha.2.2
  have h' := hb.2.2
  have h'' := hc.2.2
  have rx := laneWord a b c q hn hi ha (hx i hi)
  have rw' := laneWord a b c q hn hi hb (hw i hi)
  have rt := laneWord a b c q hn hi hc (ht i hi)
  have args := mulArgs r m n i (a := a) (b := b) (c := c) (q := q)
    (by omega) (by omega) (by omega) (by omega)
  have inp : ∀ z ∈ mulReads a b c i (x i) (w i) q, laneInput (mulLaunch r m n a b c q) i z := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact args z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact rx.1
    · exact rw'.1
    · exact rt.1
  have addr : laneAddr a i = a+8*i := laneAddr_eq (by omega) (by omega)
  have out := rx.2
  rw [addr] at out
  refine ⟨inp,out,?_⟩
  obtain ⟨cx,cw⟩ := can i hi
  have hres : x i*w i%q < B := (Nat.mod_lt _ (by omega : 0 < q)).trans (by omega)
  have proof := stage_mul a b c i _ _ _ cx cw hq
  change LaneRefines _ _ (mulReads a b c i (x i) (w i) q ++ [laneWrite a i (x i*w i%q)]) at proof
  rw [laneWrite,addr,Nat.mod_eq_of_lt hres] at proof
  apply proof.launch _ _ rfl rfl hi
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · have mem := inp z hz
    cases z with
    | read => obtain ⟨hv,ls,he,_⟩ := mem; exact ⟨hv,ls,he⟩
    | _ => contradiction
  · rw [List.mem_singleton.mp hz]
    exact ⟨_,out⟩


/-- Every stage_mul lane consumes the byte snapshot after the last gather wait.
    Only the first launch's input, twiddles and precomputations are supplied. -/
theorem aut_mul_block {r : Arena} {m : ByteMemory} {a p b c k e q : Nat} {f w : Nat → Nat}
    (ha : r.Buffer a (2^e)) (hp : r.Buffer p (2^e))
    (hb : r.Buffer b (2^e)) (hc : r.Buffer c (2^e))
    (hap : Separate a p (2^e)) (hbp : Separate b p (2^e)) (hcp : Separate c p (2^e))
    (he : e ≤ 10) (hk : k < 2*2^e) (hq : 2*q < B)
    (input : HoldsArray m a (2^e) f) (hw : HoldsArray m b (2^e) w)
    (ht : HoldsArray m c (2^e) (fun i => w i*B/q))
    (can : ∀ i < 2^e, f i < q ∧ w i < q) :
    ∃ u, Gather r p a k e m (2^e) u ∧
      ((probeJobs p a k e (2^e)).flatMap emit).foldlM (advanceWith probeRun) (.ready m) =
        some (.ready u) ∧
      (mulLaunch r u (2^e) p b c q).Admits mulKernel ∧
      MulBlock r u (2^e) p b c q (gatherValues f k e) w := by
  obtain ⟨u,run,mid,frame⟩ := aut_gather hp ha hap (by omega) hk input
  have hn : 2^e ≤ 1024 := Nat.pow_le_pow_right (by decide : 0 < 2) he
  refine ⟨u,run,?_,?_,mul_block hn hp hb hc mid (hw.frame hbp frame) (ht.frame hcp frame)
    hq (fun i hi => ⟨(can _ (sourceSlot_lt i e k)).1,(can _ hi).2⟩)⟩
  · rw [serial_effect,run.run ha]
  refine ⟨by simp [mulLaunch,scalarLaunch], ⟨hn,by change 1 ≤ 1024; decide,by change 1 ≤ 64; decide⟩, rfl,
    ?_, ?_, ?_, ?_, .nil, ?_, ?_, rfl⟩
  · intro v x h
    have := r.limit
    have := hp.2.2
    have := hb.2.2
    have := hc.2.2
    have : 0 < 2^e := Nat.two_pow_pos _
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
  · change (PTX.checkLaunchDirectives [] ⟨(1,1,1),(2^e,1,1),some (1,1,1)⟩).toOption = _
    simp only [PTX.checkLaunchDirectives, PTX.vol, Nat.mul_one, beq_iff_eq, (Nat.two_pow_pos e).ne', ite_false]
    rfl

#print axioms aut_mul_block

#print axioms LaneRefines.launch
#print axioms mul_block
end ExpLUT
