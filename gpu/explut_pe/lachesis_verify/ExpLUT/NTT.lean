import ExpLUT.Publication

/-!
A synchronized schedule for the three stage probes. A butterfly stage has
one single-CTA invocation per span. They read the same snapshot and publish
disjoint pairs at the stage boundary. The inverse follows pe_ring.cuh and
uses separate scaling and inverse-twist passes.
-/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def butterLayout (name : String) : Vars := ⟨[
  ⟨name ++ "_param_0", .param, 262144, 8, 8, []⟩,
  ⟨name ++ "_param_1", .param, 524288, 8, 8, []⟩,
  ⟨name ++ "_param_2", .param, 786432, 8, 8, []⟩,
  ⟨name ++ "_param_3", .param, 1048576, 8, 8, []⟩,
  ⟨name ++ "_param_4", .param, 1310720, 8, 8, []⟩]⟩

def butterKernel (inv : Bool) : KDecoded :=
  { body := if inv then stageDitBody else stageDifBody, sregs := [.tid .x],
    V := butterLayout (if inv then "stage_dit" else "stage_dif"), ext := none,
    dirs := [], peers := false, paired := false, warned := {} }

def butterLaunch (r : Arena) (m : ByteMemory) (h a b c d q : Nat) : KLaunch :=
  { scalarLaunch r m [a,b,c,d,q] with block := (h,1,1) }

def butterReads (a b c d i x y w q : Nat) := params [a,b,c,d,q] ++
  [laneRead a i x,laneRead b i y,laneRead c i w,laneRead d i (w*B/q)]

def butterInput (inv : Bool) (l : KLaunch) (i : Nat) : Access → Prop
  | .read sp k p v =>
    v < 2^(8*k) ∧ ∃ ls, (l.env (butterKernel inv) 0 i).elems sp k 1 p = some [ls] ∧
      ls.map (l.init (butterKernel inv)) = (List.range k).map fun j => Val.num (byteOf v j).val
  | _ => False

private theorem butterParamsAt (inv : Bool) (r : Arena) (m : ByteMemory)
    (h a b c d q i addr : Nat) :
    ((butterLaunch r m h a b c d q).env (butterKernel inv) 0 i).elems (.sp .param) 8 1 addr =
      ((butterLaunch ⟨1,8,by decide⟩ (fun _ => none) 1 0 0 0 0 0).env
        (butterKernel inv) 0 0).elems (.sp .param) 8 1 addr := by
  unfold Env.elems
  rfl

private theorem butterArgs (inv : Bool) (r : Arena) (m : ByteMemory) (h i : Nat)
    {a b c d q : Nat} (ha : a < B) (hb : b < B) (hc : c < B) (hd : d < B) (hq : q < B) :
    ∀ x ∈ params [a,b,c,d,q], butterInput inv (butterLaunch r m h a b c d q) i x := by
  intro x hx
  change x ∈ [Access.read (.sp .param) 8 262144 a, .read (.sp .param) 8 524288 b,
    .read (.sp .param) 8 786432 c, .read (.sp .param) 8 1048576 d,
    .read (.sp .param) 8 1310720 q] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact ⟨ha, (List.range 8).map (Loc.byte ((if inv then "stage_dit" else "stage_dif") ++ "_param_0") none),
      by rw [butterParamsAt]; cases inv <;> decide +kernel, by cases inv <;> rfl⟩
  · exact ⟨hb, (List.range 8).map (Loc.byte ((if inv then "stage_dit" else "stage_dif") ++ "_param_1") none),
      by rw [butterParamsAt]; cases inv <;> decide +kernel, by cases inv <;> rfl⟩
  · exact ⟨hc, (List.range 8).map (Loc.byte ((if inv then "stage_dit" else "stage_dif") ++ "_param_2") none),
      by rw [butterParamsAt]; cases inv <;> decide +kernel, by cases inv <;> rfl⟩
  · exact ⟨hd, (List.range 8).map (Loc.byte ((if inv then "stage_dit" else "stage_dif") ++ "_param_3") none),
      by rw [butterParamsAt]; cases inv <;> decide +kernel, by cases inv <;> rfl⟩
  · exact ⟨hq, (List.range 8).map (Loc.byte ((if inv then "stage_dit" else "stage_dif") ++ "_param_4") none),
      by rw [butterParamsAt]; cases inv <;> decide +kernel, by cases inv <;> rfl⟩

private theorem butterWord {r : Arena} {m : ByteMemory} {h i p v : Nat} (inv : Bool)
    (a b c d q : Nat) (hn : h ≤ 1024) (hi : i < h) (hp : r.Buffer p h)
    (hv : HoldsWord m (p+8*i) v) :
    butterInput inv (butterLaunch r m h a b c d q) i (laneRead p i v) ∧
    ((butterLaunch r m h a b c d q).env (butterKernel inv) 0 i).elems (.sp .global) 8 1 (p+8*i) =
      some [heapWord r (p+8*i)] := by
  have hlim := r.limit
  have lim := hp.2.2
  rw [laneRead,laneAddr_eq (by omega) (by omega)]
  have hs := slot_buffer hp hi
  have he := arena_elems m [a,b,c,d,q] hs
  have he' : ((butterLaunch r m h a b c d q).env (butterKernel inv) 0 i).elems
      (.sp .global) 8 1 (p+8*i) = some [heapWord r (p+8*i)] := by
    unfold Env.elems at he ⊢
    exact he
  refine ⟨⟨hv.1,_,he',?_⟩,he'⟩
  obtain ⟨_,ls,heq,hval⟩ := arena_read [a,b,c,d,q] hs hv
  rw [he] at heq
  cases heq
  exact hval

private theorem butterAdmits (r : Arena) (m : ByteMemory) (inv : Bool)
    {h a b c d q : Nat} (hh : 0 < h) (hn : h ≤ 1024)
    (ha : a < B) (hb : b < B) (hc : c < B) (hd : d < B) (hq : q < B) :
    (butterLaunch r m h a b c d q).Admits (butterKernel inv) := by
  refine ⟨by simp [butterLaunch,scalarLaunch], ⟨hn,by change 1 ≤ 1024; decide,by change 1 ≤ 64; decide⟩, rfl,
    ?_, ?_, ?_, ?_, .nil, ?_, ?_, rfl⟩
  · intro v x hv
    simp [butterKernel,KDecoded.params,butterLayout,butterLaunch,scalarLaunch] at hv
    rcases hv with hv|hv|hv|hv|hv <;> obtain ⟨rfl,rfl⟩ := hv <;> change _ < B <;> assumption
  · intro v hv
    rw [List.mem_singleton.mp hv]
    exact r.limit
  · intro i j v w hi hj hne
    have hi' : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
    have hj' : j < 1 := (List.getElem?_eq_some_iff.mp hj).1
    omega
  · intro _ _ c t n _ _
    rw [Vars.locateIn_generic]
    split_ifs <;> rfl
  · intro _ hv
    exact False.elim (List.not_mem_nil hv)
  · change (PTX.checkLaunchDirectives [] ⟨(1,1,1),(h,1,1),some (1,1,1)⟩).toOption = _
    simp only [PTX.checkLaunchDirectives, PTX.vol, Nat.mul_one, beq_iff_eq, hh.ne', ite_false]
    rfl

def nttPair (inv : Bool) (x y w q : Nat) : Nat × Nat :=
  if inv then ((x+y*w%q)%q,(x+q-y*w%q)%q)
  else ((x+y)%q,((x+q-y)%q)*w%q)

private theorem pairRange (inv : Bool) (x y w : Nat) {q : Nat} (hq : 0 < q) :
    (nttPair inv x y w q).1 < q ∧ (nttPair inv x y w q).2 < q := by
  cases inv <;> constructor <;> exact Nat.mod_lt _ hq

/-- Both outputs of every active lane, with all read values traced to the
    launch's initial heap or arguments. -/
def ButterBlock (inv : Bool) (r : Arena) (m : ByteMemory) (h a b c d q : Nat)
    (x y w u v : Nat → Nat) : Prop :=
  let l := butterLaunch r m h a b c d q
  l.Admits (butterKernel inv) ∧ ∀ i < h,
    let e := l.env (butterKernel inv) 0 i
    let reads := butterReads a b c d i (x i) (y i) (w i) q
    (∀ z ∈ reads, butterInput inv l i z) ∧
    e.elems (.sp .global) 8 1 (a+8*i) = some [heapWord r (a+8*i)] ∧
    e.elems (.sp .global) 8 1 (b+8*i) = some [heapWord r (b+8*i)] ∧
    Progress e e.start (reads ++ [.write (a+8*i) (u i), .write (b+8*i) (v i)])

theorem butter_block (inv : Bool) {r : Arena} {m : ByteMemory} {h a b c d q : Nat}
    {x y w u v : Nat → Nat} (hh : 0 < h) (hn : h ≤ 1024)
    (ha : r.Buffer a h) (hb : r.Buffer b h) (hc : r.Buffer c h) (hd : r.Buffer d h)
    (hx : HoldsArray m a h x) (hy : HoldsArray m b h y) (hw : HoldsArray m c h w)
    (ht : HoldsArray m d h (fun i => w i*B/q))
    (hq : 2*q < B) (can : ∀ i < h, x i < q ∧ y i < q ∧ w i < q)
    (res : ∀ i < h, (u i,v i) = nttPair inv (x i) (y i) (w i) q) :
    ButterBlock inv r m h a b c d q x y w u v := by
  have lim := r.limit
  have la := ha.2.2
  have lb := hb.2.2
  have lc := hc.2.2
  have ld := hd.2.2
  refine ⟨butterAdmits r m inv hh hn (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
  intro i hi
  have rx := butterWord inv a b c d q hn hi ha (hx i hi)
  have ry := butterWord inv a b c d q hn hi hb (hy i hi)
  have rw' := butterWord inv a b c d q hn hi hc (hw i hi)
  have rt := butterWord inv a b c d q hn hi hd (ht i hi)
  have args := butterArgs inv r m h i (a := a) (b := b) (c := c) (d := d) (q := q)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have inp : ∀ z ∈ butterReads a b c d i (x i) (y i) (w i) q,
      butterInput inv (butterLaunch r m h a b c d q) i z := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact args z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact rx.1
    · exact ry.1
    · exact rw'.1
    · exact rt.1
  refine ⟨inp,rx.2,ry.2,?_⟩
  obtain ⟨cx,cy,cw⟩ := can i hi
  have pair := res i hi
  have range := pairRange inv (x i) (y i) (w i) (by omega : 0 < q)
  rw [← pair] at range
  have hu : u i < B := range.1.trans (by omega)
  have hv : v i < B := range.2.trans (by omega)
  have proof : LaneRefines (butterKernel inv).body i
      (butterflyTrace a b c d i (x i) (y i) (w i) q (u i) (v i)) := by
    rw [show u i = _ from congrArg Prod.fst pair,show v i = _ from congrArg Prod.snd pair]
    cases inv
    · exact stage_dif a b c d i _ _ _ _ cx cy cw hq
    · exact stage_dit a b c d i _ _ _ _ cx cy cw hq
  change LaneRefines _ _ (butterReads a b c d i (x i) (y i) (w i) q ++
    [laneWrite a i (u i),laneWrite b i (v i)]) at proof
  rw [laneWrite,laneWrite,laneAddr_eq (by omega) (by omega),laneAddr_eq (by omega) (by omega),
    Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] at proof
  apply proof.launch _ _ rfl rfl hi
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · have mem := inp z hz
    cases z with
    | read => obtain ⟨hz,ls,he,_⟩ := mem; exact ⟨hz,ls,he⟩
    | _ => contradiction
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact ⟨_,rx.2⟩
    · exact ⟨_,ry.2⟩

#print axioms butter_block

/-- One span starts at k and uses h lanes. -/
def NTTSpan (n h k : Nat) := 2*h ∣ k ∧ k + 2*h ≤ n

private theorem splitSlot {h n i : Nat} (hh : 0 < h) (hd : 2*h ∣ n) (hi : i < n) :
    ∃ k j, NTTSpan n h k ∧ j < h ∧ (i = k+j ∨ i = k+h+j) := by
  let k := 2*h*(i/(2*h))
  have hk : 2*h ∣ k := dvd_mul_right _ _
  have hi' : i%(2*h) + k = i := Nat.mod_add_div _ _
  have rem := Nat.mod_lt i (by omega : 0 < 2*h)
  have hbound := Nat.le_of_dvd (by omega : 0 < n-k) (Nat.dvd_sub hd hk)
  by_cases hj : i%(2*h) < h
  · exact ⟨k,i%(2*h),⟨hk,by omega⟩,hj,Or.inl (by omega)⟩
  exact ⟨k,i%(2*h)-h,⟨hk,by omega⟩,by omega,Or.inr (by omega)⟩

/-- Every pair of separate lane identities owns disjoint 8-byte data
    words, even if the lanes belong to different spans. -/
theorem ntt_disjoint {h n k l i j : Nat}
    (hk : NTTSpan n h k) (hl : NTTSpan n h l)
    (hi : i < h) (hj : j < h) (hne : k ≠ l ∨ i ≠ j) (a : Nat)
    {x y : Nat} (hx : x = k+i ∨ x = k+h+i) (hy : y = l+j ∨ y = l+h+j) :
    a+8*x+8 ≤ a+8*y ∨ a+8*y+8 ≤ a+8*x := by
  rcases lt_trichotomy k l with lt|eq|gt
  · have := Nat.le_of_dvd (by omega : 0 < l-k) (Nat.dvd_sub hl.1 hk.1)
    omega
  · omega
  · have := Nat.le_of_dvd (by omega : 0 < k-l) (Nat.dvd_sub hk.1 hl.1)
    omega

inductive NTTStage where
  | point (w : Nat → Nat)
  | pairs (inv : Bool) (h : Nat) (w : Nat → Nat)

def NTTStage.weight : NTTStage → Nat → Nat
  | .point w | .pairs _ _ w => w

def NTTStage.shape (n : Nat) : NTTStage → Prop
  | .point _ => True
  | .pairs _ h _ => 0 < h ∧ 2*h ∣ n

def NTTStage.eval (q : Nat) (x : Nat → Nat) : NTTStage → Nat → Nat
  | .point w, i => x i * w i % q
  | .pairs inv h w, i =>
    let offset := i % (2*h)
    let j := if offset < h then offset else offset - h
    let k := i - offset
    let z := nttPair inv (x (k+j)) (x (k+h+j)) (w j) q
    if offset < h then z.1 else z.2

private theorem eval_pair {n k h : Nat} (hk : NTTSpan n h k) (q : Nat)
    (inv : Bool) (x w : Nat → Nat) (j : Nat) (hj : j < h) :
    let y := NTTStage.eval q x (.pairs inv h w)
    (y (k+j), y (k+h+j)) = nttPair inv (x (k+j)) (x (k+h+j)) (w j) q := by
  have low : (k+j)%(2*h) = j := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hk.1, Nat.zero_add, Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
  have high : (k+h+j)%(2*h) = h+j := by
    rw [Nat.add_assoc,Nat.add_mod,Nat.mod_eq_zero_of_dvd hk.1, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega)]
  simp only [NTTStage.eval,low,high,ite_eq_left hj, ite_eq_right (by omega : ¬h+j < h),
    show k+h+j-(h+j) = k by omega, Nat.add_sub_cancel,Nat.add_sub_cancel_left, Prod.mk.eta]

private theorem eval_lt (s : NTTStage) (x : Nat → Nat) {q : Nat} (hq : 0 < q) (i : Nat) :
    s.eval q x i < q := by
  cases s with
  | point => exact Nat.mod_lt _ hq
  | pairs inv h w =>
    simp only [NTTStage.eval]
    split
    · exact (pairRange inv _ _ _ hq).1
    · exact (pairRange inv _ _ _ hq).2

private theorem subbuffer {r : Arena} {a n : Nat} (ha : r.Buffer a n) (k h : Nat)
    (hk : k+h ≤ n) : r.Buffer (a+8*k) h := by
  obtain ⟨h1,h2,h3⟩ := ha
  exact ⟨by omega,by omega,by omega⟩

private theorem subarray {m : ByteMemory} {a n : Nat} {x : Nat → Nat}
    (hx : HoldsArray m a n x) (k h : Nat) (hk : k+h ≤ n) :
    HoldsArray m (a+8*k) h (fun i => x (k+i)) := by
  intro i hi
  rw [show a+8*k+8*i = a+8*(k+i) by omega]
  exact hx (k+i) (by omega)

private theorem butterParamApart (r : Arena) (m : ByteMemory) (inv : Bool)
    (h a b c d q i : Nat) (x : Access) (hx : x ∈ params [a,b,c,d,q]) (k : Nat) :
    Loc.heap 0 k ∉ mulReadLocs ((butterLaunch r m h a b c d q).env (butterKernel inv) 0 i) x := by
  change x ∈ [Access.read (.sp .param) 8 262144 a, .read (.sp .param) 8 524288 b,
    .read (.sp .param) 8 786432 c, .read (.sp .param) 8 1048576 d,
    .read (.sp .param) 8 1310720 q] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  let name := if inv then "stage_dit" else "stage_dif"
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · rw [mulReadLocs,locations,butterParamsAt]
    suffices ht : Loc.heap 0 k ∉ (List.range 8).map (Loc.byte (name ++ "_param_0") none) by
      cases inv <;> exact ht
    simp
  · rw [mulReadLocs,locations,butterParamsAt]
    suffices ht : Loc.heap 0 k ∉ (List.range 8).map (Loc.byte (name ++ "_param_1") none) by
      cases inv <;> exact ht
    simp
  · rw [mulReadLocs,locations,butterParamsAt]
    suffices ht : Loc.heap 0 k ∉ (List.range 8).map (Loc.byte (name ++ "_param_2") none) by
      cases inv <;> exact ht
    simp
  · rw [mulReadLocs,locations,butterParamsAt]
    suffices ht : Loc.heap 0 k ∉ (List.range 8).map (Loc.byte (name ++ "_param_3") none) by
      cases inv <;> exact ht
    simp
  · rw [mulReadLocs,locations,butterParamsAt]
    suffices ht : Loc.heap 0 k ∉ (List.range 8).map (Loc.byte (name ++ "_param_4") none) by
      cases inv <;> exact ht
    simp

private theorem butterLoc {r : Arena} (m : ByteMemory) (inv : Bool) {h i p : Nat}
    (a b c d q v : Nat) (hn : h ≤ 1024) (hi : i < h) (hp : r.Buffer p h) :
    mulReadLocs ((butterLaunch r m h a b c d q).env (butterKernel inv) 0 i) (laneRead p i v) =
      heapWord r (p+8*i) := by
  have := r.limit
  have := hp.2.2
  rw [laneRead,laneAddr_eq (by omega) (by omega),mulReadLocs,locations]
  have he := arena_elems m [a,b,c,d,q] (slot_buffer hp hi)
  have he' : ((butterLaunch r m h a b c d q).env (butterKernel inv) 0 i).elems (.sp .global) 8 1 (p+8*i) =
      some [heapWord r (p+8*i)] := by
    unfold Env.elems at he ⊢
    exact he
  rw [he']
  rfl

/-- Disjointness across all spans of one stage. Both halves are writable
    data. The two shared arrays of twiddles and Shoup factors are read-only. -/
def ButterDisjoint (inv : Bool) (r : Arena) (m : ByteMemory) (n h a b c q : Nat)
    (x w : Nat → Nat) :=
  ∀ k l, NTTSpan n h k → NTTSpan n h l → ∀ i < h, ∀ j < h, (k ≠ l ∨ i ≠ j) →
    ∀ u, (u = k+i ∨ u = k+h+i) → ∀ z ∈ heapWord r (a+8*u),
    z ∉ heapWord r (a+8*(l+j)) ∧ z ∉ heapWord r (a+8*(l+h+j)) ∧
    ∀ t ∈ butterReads (a+8*l) (a+8*(l+h)) b c j (x (l+j)) (x (l+h+j)) (w j) q,
      z ∉ mulReadLocs ((butterLaunch r m h (a+8*l) (a+8*(l+h)) b c q).env
        (butterKernel inv) 0 j) t

theorem butter_disjoint (inv : Bool) {r : Arena} (m : ByteMemory) {n h a b c : Nat}
    (q : Nat) (x w : Nat → Nat) (hn : n ≤ 1024)
    (ha : r.Buffer a n) (hb : r.Buffer b n) (hc : r.Buffer c n)
    (hba : Separate b a n) (hca : Separate c a n) :
    ButterDisjoint inv r m n h a b c q x w := by
  intro k l hk hl i hi j hj hne u hu z hz
  have hk' := hk.2
  have hl' := hl.2
  have aa := ha.2.1
  have bb := hb.2.1
  have cc := hc.2.1
  have ha' : r.base ≤ a+8*u := by omega
  have left := heapApart ha' (by omega : r.base ≤ a+8*(l+j))
    (ntt_disjoint hk hl hi hj hne a hu (Or.inl rfl)) z hz
  have right := heapApart ha' (by omega : r.base ≤ a+8*(l+h+j))
    (ntt_disjoint hk hl hi hj hne a hu (Or.inr rfl)) z hz
  refine ⟨left,right,?_⟩
  intro t ht
  rcases List.mem_append.mp ht with ht|ht
  · obtain ⟨f,_,rfl⟩ := List.mem_map.mp hz
    exact butterParamApart r m inv _ _ _ _ _ _ j t ht _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  unfold Separate at hba hca
  have hb' : r.Buffer b h := ⟨hb.1,bb,by have := hb.2.2; omega⟩
  have hc' : r.Buffer c h := ⟨hc.1,cc,by have := hc.2.2; omega⟩
  have hh : h ≤ 1024 := by omega
  rcases ht with rfl|rfl|rfl|rfl
  · rw [butterLoc m inv _ _ _ _ _ _ hh hj (subbuffer ha l h (by omega)),
      show a+8*l+8*j = a+8*(l+j) by omega]
    exact left
  · rw [butterLoc m inv _ _ _ _ _ _ hh hj (subbuffer ha (l+h) h (by omega)),
      show a+8*(l+h)+8*j = a+8*(l+h+j) by omega]
    exact right
  · rw [butterLoc m inv _ _ _ _ _ _ hh hj hb']
    exact heapApart ha' (by omega) (by omega) z hz
  · rw [butterLoc m inv _ _ _ _ _ _ hh hj hc']
    exact heapApart ha' (by omega) (by omega) z hz

/-- Table addresses and a publication order for each pass. Tables may be
    reused whenever their contents agree. -/
structure NTTBuffers where
  factors : NTTStage → Nat
  precomp : NTTStage → Nat
  order : NTTStage → List Nat

def NTTBuffers.pass (b : NTTBuffers) (s : NTTStage) : MulPass :=
  ⟨b.factors s,b.precomp s,s.weight,b.order s⟩

def NTTBuffers.resident (b : NTTBuffers) (r : Arena) (m : ByteMemory) (n a q : Nat)
    (s : NTTStage) : Prop :=
  r.Buffer (b.factors s) n ∧ r.Buffer (b.precomp s) n ∧
  Separate (b.factors s) a n ∧ Separate (b.precomp s) a n ∧
  HoldsArray m (b.factors s) n s.weight ∧
  HoldsArray m (b.precomp s) n (fun i => s.weight i*B/q) ∧
  (b.order s).Perm (List.range n)

def NTTBlocks (r : Arena) (m : ByteMemory) (n a q : Nat) (buf : NTTBuffers)
    (x : Nat → Nat) (s : NTTStage) : Prop :=
  let b := buf.factors s
  let c := buf.precomp s
  let y := s.eval q x
  match s with
  | .point w => (mulLaunch r m n a b c q).Admits mulKernel ∧
      MulBlock r m n a b c q x w ∧ MulDisjoint r m n a b c q x w
  | .pairs inv h w =>
      (∀ i < n, ∃ k j, NTTSpan n h k ∧ j < h ∧ (i = k+j ∨ i = k+h+j)) ∧
      ButterDisjoint inv r m n h a b c q x w ∧
      ∀ k, NTTSpan n h k →
        ButterBlock inv r m h (a+8*k) (a+8*(k+h)) b c q
          (fun i => x (k+i)) (fun i => x (k+h+i)) w
          (fun i => y (k+i)) (fun i => y (k+h+i))

/-- Each stage consumes the preceding stage's synchronized byte snapshot.
    No subsequent argument supplies coefficient bytes. -/
inductive NTTChain (r : Arena) (n a q : Nat) (buf : NTTBuffers) :
    ByteMemory → (Nat → Nat) → List NTTStage → ByteMemory → Prop
  | done {m x} : NTTChain r n a q buf m x [] m
  | step {m x s rest out} :
      NTTBlocks r m n a q buf x s →
      (buf.order s).Perm (List.range n) →
      NTTChain r n a q buf (publishWords m a (s.eval q x) (buf.order s))
        (s.eval q x) rest out →
      NTTChain r n a q buf m x (s::rest) out

private theorem nttBlocks_run {r : Arena} {m : ByteMemory} {n a q : Nat}
    {buf : NTTBuffers} {x : Nat → Nat} {s : NTTStage}
    (hn₀ : 0 < n) (hn : n ≤ 1024) (ha : r.Buffer a n) (hq : 2*q < B)
    (hx : HoldsArray m a n x) (can : ∀ i < n, x i < q)
    (shape : s.shape n) (weight : ∀ i < n, s.weight i < q)
    (resident : buf.resident r m n a q s) :
    NTTBlocks r m n a q buf x s := by
  cases s with
  | point w =>
    let p := buf.pass (.point w)
    obtain ⟨b,c,ba,ca,hw,ht,perm⟩ := resident
    have ready : p.ready r m n a q := ⟨b,c,ba,ca,hw,ht,weight,perm⟩
    have chain := (mul_pipeline (ps := [p]) hn₀ hn ha hq hx can
      (fun t h => by rw [List.mem_singleton.mp h]; exact ready)).1
    cases chain with
    | step admitLaunch block disj _ _ _ => exact ⟨admitLaunch,block,disj⟩
  | pairs inv h w =>
    obtain ⟨hh,dvd⟩ := shape
    obtain ⟨b,c,ba,ca,hw,ht,_⟩ := resident
    refine ⟨fun i hi => splitSlot hh dvd hi,butter_disjoint inv m q x w hn ha b c ba ca,?_⟩
    intro k hk
    have bound := hk.2
    exact butter_block inv hh (by omega)
      (subbuffer ha k h (by omega)) (subbuffer ha (k+h) h (by omega))
      ⟨b.1,b.2.1,by have := b.2.2; omega⟩ ⟨c.1,c.2.1,by have := c.2.2; omega⟩
      (subarray hx k h (by omega)) (subarray hx (k+h) h (by omega))
      (fun i hi => hw i (by omega)) (fun i hi => ht i (by omega)) hq
      (fun i hi => ⟨can (k+i) (by omega),can (k+h+i) (by omega),weight i (by omega)⟩)
      (eval_pair hk q inv x w)

/-- Interpreter for a synchronized pass. Coefficients and factors are read
    from the byte snapshot. Only the schedule and addresses come from the host. -/
def nttWait (buf : NTTBuffers) (a q : Nat) (m : ByteMemory) (s : NTTStage) :=
  let x := fun i => unpack m (a+8*i) 8
  let w := fun i => unpack m (buf.factors s+8*i) 8
  let pass : NTTStage := match s with
    | .point _ => .point w
    | .pairs inv h _ => .pairs inv h w
  publishWords m a (pass.eval q x) (buf.order s)

private theorem publishAgree (m : ByteMemory) (a : Nat) {x y : Nat → Nat}
    (order : List Nat) (h : ∀ i ∈ order, x i = y i) :
    publishWords m a x order = publishWords m a y order := by
  unfold publishWords
  induction order generalizing m with
  | nil => rfl
  | cons i order ih =>
    rw [List.foldl_cons,List.foldl_cons,h i List.mem_cons_self]
    exact ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem wait_eq {r : Arena} {m : ByteMemory} {n a q : Nat} {buf : NTTBuffers}
    {x : Nat → Nat} {s : NTTStage} (shape : s.shape n)
    (resident : buf.resident r m n a q s) (hx : HoldsArray m a n x) :
    nttWait buf a q m s = publishWords m a (s.eval q x) (buf.order s) := by
  obtain ⟨_,_,_,_,hw,_,perm⟩ := resident
  unfold nttWait
  apply publishAgree
  intro i hi
  have bound := List.mem_range.mp (perm.mem_iff.mp hi)
  cases s with
  | point w =>
    simp only [NTTStage.eval,(hx i bound).unpack_eq,(hw i bound).unpack_eq]
    rfl
  | pairs inv h w =>
    obtain ⟨k,j,hk,hj,which⟩ := splitSlot shape.1 shape.2 bound
    have ends := hk.2
    let x' := fun t => unpack m (a+8*t) 8
    let w' := fun t => unpack m (buf.factors (.pairs inv h w)+8*t) 8
    have pairs := eval_pair hk q inv x' w' j hj
    rw [show x' (k+j) = x (k+j) from (hx (k+j) (by omega)).unpack_eq,
      show x' (k+h+j) = x (k+h+j) from (hx (k+h+j) (by omega)).unpack_eq,
      show w' j = w j from (hw j (by omega)).unpack_eq,← eval_pair hk q inv x w j hj] at pairs
    rcases which with rfl|rfl
    · exact congrArg Prod.fst pairs
    · exact congrArg Prod.snd pairs

theorem ntt_pipeline {r : Arena} {m : ByteMemory} {n a q : Nat}
    {buf : NTTBuffers} {x : Nat → Nat} {ss : List NTTStage}
    (hn₀ : 0 < n) (hn : n ≤ 1024) (ha : r.Buffer a n) (hq : 2*q < B)
    (hx : HoldsArray m a n x) (can : ∀ i < n, x i < q)
    (valid : ∀ s ∈ ss, s.shape n ∧ ∀ i < n, s.weight i < q)
    (resident : ∀ s ∈ ss, buf.resident r m n a q s) :
    let out := ss.foldl (nttWait buf a q) m
    NTTChain r n a q buf m x ss out ∧
      HoldsArray out a n (ss.foldl (NTTStage.eval q) x) ∧
      UnchangedOutside m out a n := by
  induction ss generalizing m x with
  | nil => exact ⟨.done,hx,fun _ _ => rfl⟩
  | cons s ss ih =>
    obtain ⟨shape,weight⟩ := valid s List.mem_cons_self
    have ready := resident s List.mem_cons_self
    have run := nttBlocks_run hn₀ hn ha hq hx can shape weight ready
    have small := eval_lt s x (Nat.lt_of_le_of_lt (Nat.zero_le _) (can 0 hn₀))
    have perm := ready.2.2.2.2.2.2
    obtain ⟨mid,frame⟩ := publishWords_array perm m a (s.eval q x)
      (fun i _ => (small i).trans (by omega))
    obtain ⟨next,res,keep⟩ := ih mid (fun i _ => small i)
      (fun t ht => valid t (List.mem_cons_of_mem s ht)) (by
        intro t ht
        obtain ⟨b,c,ba,ca,w,v,o⟩ := resident t (List.mem_cons_of_mem s ht)
        exact ⟨b,c,ba,ca,w.frame ba frame,v.frame ca frame,o⟩)
    simp only [List.foldl_cons,wait_eq shape ready hx]
    exact ⟨.step run perm next,res,fun j hj => (keep j hj).trans (frame j hj)⟩

/-- Powers and precomputations are supplied in separate read-only arrays.
    Inverse powers use the wrapped index of pe_ring.cuh. -/
def nttLevel (inv : Bool) (n q psi level : Nat) : NTTStage :=
  let h := 2^level
  .pairs inv h fun j =>
    let e := j*(2*n/(2*h))
    psi^(if inv then (2*n-e)%(2*n) else e) % q

def nttSpans (inv : Bool) (bits q psi : Nat) : List NTTStage :=
  let levels := List.range bits
  (if inv then levels else levels.reverse).map (nttLevel inv (2^bits) q psi)

def nttForward (bits q psi : Nat) : List NTTStage :=
  .point (fun i => psi^i % q) :: nttSpans false bits q psi

def nttInverse (bits q psi invN : Nat) : List NTTStage :=
  let n := 2^bits
  nttSpans true bits q psi ++
    [.point (fun _ => invN),.point (fun i => psi^((2*n-i)%(2*n)) % q)]

private theorem spans_valid (inv : Bool) (bits q psi : Nat) (pos : 0 < q) :
    ∀ s ∈ nttSpans inv bits q psi, s.shape (2^bits) ∧ ∀ i < 2^bits, s.weight i < q := by
  intro s hs
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hs
  have lt : l < bits := by cases inv <;> simpa using hl
  refine ⟨⟨Nat.two_pow_pos l,?_⟩,fun i _ => Nat.mod_lt _ pos⟩
  rw [Nat.mul_comm,← pow_succ]
  exact Nat.pow_dvd_pow 2 lt

private theorem ntt_valid (bits q psi invN : Nat) (hscale : invN < q) :
    ∀ s ∈ nttForward bits q psi ++ nttInverse bits q psi invN,
      s.shape (2^bits) ∧ ∀ i < 2^bits, s.weight i < q := by
  have pos : 0 < q := by omega
  intro s hs
  simp only [nttForward,nttInverse,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with (rfl|fwd)|(rev|rfl|rfl)
  · exact ⟨trivial,fun i _ => Nat.mod_lt _ pos⟩
  · exact spans_valid false bits q psi pos _ fwd
  · exact spans_valid true bits q psi pos _ rev
  · exact ⟨trivial,fun _ _ => hscale⟩
  · exact ⟨trivial,fun i _ => Nat.mod_lt _ pos⟩

def nttSchedule (inv : Bool) (bits q psi invN : Nat) :=
  if inv then nttInverse bits q psi invN else nttForward bits q psi

/-- Either transform in isolation on arbitrary canonical input. -/
theorem ntt_transform (inv : Bool) {r : Arena} {m : ByteMemory} {bits a q psi invN : Nat}
    {buf : NTTBuffers} {x : Nat → Nat}
    (he : bits ≤ 10) (ha : r.Buffer a (2^bits)) (hq : 2*q < B) (hscale : invN < q)
    (hx : HoldsArray m a (2^bits) x) (can : ∀ i < 2^bits, x i < q)
    (resident : ∀ s ∈ nttSchedule inv bits q psi invN,
        buf.resident r m (2^bits) a q s) :
    let schedule := nttSchedule inv bits q psi invN
    let out := schedule.foldl (nttWait buf a q) m
    NTTChain r (2^bits) a q buf m x schedule out ∧
      (∀ i < 2^bits, unpack out (a+8*i) 8 = schedule.foldl (NTTStage.eval q) x i) ∧
      UnchangedOutside m out a (2^bits) := by
  have hn : 2^bits ≤ 1024 := Nat.pow_le_pow_right (by decide : 0 < 2) he
  obtain ⟨chain,result,frame⟩ :=
    ntt_pipeline (Nat.two_pow_pos bits) hn ha hq hx can (by
      intro s hs
      apply ntt_valid bits q psi invN hscale
      unfold nttSchedule at hs
      split at hs
      · exact List.mem_append_right _ hs
      · exact List.mem_append_left _ hs) resident
  exact ⟨chain,fun i hi => (result i hi).unpack_eq,frame⟩

/-- Forward twist and descending DIF, then ascending DIT, scaling and
    inverse twist. The final bytes are the result of the entire recurrence.
    We do not require a primitive root to verify execution of the schedule. -/
theorem ntt_forward_inverse {r : Arena} {m : ByteMemory} {bits a q psi invN : Nat}
    {buf : NTTBuffers} {x : Nat → Nat}
    (he : bits ≤ 10) (ha : r.Buffer a (2^bits)) (hq : 2*q < B) (hscale : invN < q)
    (hx : HoldsArray m a (2^bits) x) (can : ∀ i < 2^bits, x i < q)
    (resident : ∀ s ∈ nttForward bits q psi ++ nttInverse bits q psi invN,
        buf.resident r m (2^bits) a q s) :
    let fwd := nttForward bits q psi
    let rev := nttInverse bits q psi invN
    let out := (fwd ++ rev).foldl (nttWait buf a q) m
    NTTChain r (2^bits) a q buf m x (fwd ++ rev) out ∧
      (∀ i < 2^bits, unpack out (a+8*i) 8 =
        rev.foldl (NTTStage.eval q) (fwd.foldl (NTTStage.eval q) x) i) ∧
      UnchangedOutside m out a (2^bits) := by
  have hn : 2^bits ≤ 1024 := Nat.pow_le_pow_right (by decide : 0 < 2) he
  obtain ⟨chain,result,frame⟩ :=
    ntt_pipeline (Nat.two_pow_pos bits) hn ha hq hx can (ntt_valid bits q psi invN hscale) resident
  rw [List.foldl_append (f := NTTStage.eval q)] at result
  exact ⟨chain,fun i hi => (result i hi).unpack_eq,frame⟩

#print axioms ntt_disjoint
#print axioms butter_disjoint
#print axioms ntt_pipeline
#print axioms ntt_transform
#print axioms ntt_forward_inverse

private theorem undoPower {psi n q i : Nat} (hi : i < 2*n)
    (root : psi^(2*n) ≡ 1 [MOD q]) :
    (psi^i % q) * (psi^((2*n-i)%(2*n)) % q) ≡ 1 [MOD q] := by
  apply ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).trans
  by_cases zero : i = 0
  · simp [zero,Nat.ModEq]
  rw [Nat.mod_eq_of_lt (by omega : 2*n-i < 2*n), ← pow_add,Nat.add_sub_of_le hi.le]
  exact root

/-- Each inverse butterfly cancels a forward butterfly even if the
    intervening stages have introduced a common factor c. -/
private theorem undoPair {q u v c x y w iw : Nat} (hy : y < q)
    (tw : w * iw ≡ 1 [MOD q])
    (hu : u ≡ c * (nttPair false x y w q).1 [MOD q])
    (hv : v ≡ c * (nttPair false x y w q).2 [MOD q]) :
    (nttPair true u v iw q).1 ≡ c*2*x [MOD q] ∧
    (nttPair true u v iw q).2 ≡ c*2*y [MOD q] := by
  change u ≡ c*((x+y)%q) [MOD q] at hu
  change v ≡ c*(((x+q-y)%q)*w%q) [MOD q] at hv
  have sum := hu.trans ((Nat.mod_modEq _ _).mul_left c)
  have dif : v*iw%q ≡ c*(x+q-y) [MOD q] := by
    apply (Nat.mod_modEq _ _).trans
    apply ((hv.trans ((Nat.mod_modEq _ _).mul_left c)).mul_right iw).trans
    rw [← Nat.mul_assoc c,Nat.mul_assoc (c * ((x+q-y)%q))]
    apply (tw.mul_left _).trans
    rw [Nat.mul_one]
    exact (Nat.mod_modEq _ _).mul_left c
  constructor
  · change (u+v*iw%q)%q ≡ _ [MOD q]
    apply ((Nat.mod_modEq _ _).trans (sum.add dif)).trans
    rw [← Nat.mul_add,show x+y+(x+q-y) = 2*x+q by omega,Nat.mul_assoc c]
    exact Nat.ModEq.mul_left c (by simp [Nat.ModEq])
  · change (u+q-v*iw%q)%q ≡ _ [MOD q]
    apply (Nat.mod_modEq _ _).trans
    apply dif.add_right_cancel
    rw [Nat.sub_add_cancel (by have := Nat.mod_lt (v*iw) (by omega : 0 < q); omega),
      Nat.mul_assoc c,← Nat.mul_add,show 2*y+(x+q-y) = x+y+q by omega]
    apply Nat.ModEq.trans _ (Nat.ModEq.mul_left c (show x+y ≡ x+y+q [MOD q] by simp [Nat.ModEq]))
    exact Nat.ModEq.trans (by simp [Nat.ModEq] : u+q ≡ u [MOD q]) sum

private theorem undoLevel {q n psi l c : Nat} (x z : Nat → Nat)
    (hd : 2*2^l ∣ n) (root : psi^(2*n) ≡ 1 [MOD q])
    (can : ∀ i < n, x i < q)
    (mid : ∀ i < n, z i ≡ c * (nttLevel false n q psi l).eval q x i [MOD q]) :
    ∀ i < n, (nttLevel true n q psi l).eval q z i ≡ c*2*x i [MOD q] := by
  intro i hi
  let h := 2^l
  let exponent := fun j => j*(2*n/(2*h))
  let w := fun j => psi^(exponent j) % q
  let iw := fun j => psi^((2*n-exponent j)%(2*n)) % q
  have hh : 0 < h := Nat.two_pow_pos l
  obtain ⟨k,j,hk,hj,which⟩ := splitSlot hh hd hi
  have bound := hk.2
  have lt : exponent j < 2*n := by
    have big : 2*h ≤ n := by omega
    have pos : 0 < 2*n/(2*h) := Nat.div_pos (by omega) (by omega)
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : j < 2*h) pos)
      (Nat.mul_div_le _ _)
  have fwd := eval_pair hk q false x w j hj
  have rev := eval_pair hk q true z iw j hj
  have low := mid (k+j) (by omega)
  have high := mid (k+h+j) (by omega)
  change z (k+j) ≡ c * (NTTStage.pairs false h w).eval q x (k+j) [MOD q] at low
  change z (k+h+j) ≡ c * (NTTStage.pairs false h w).eval q x (k+h+j) [MOD q] at high
  have fst := congrArg Prod.fst fwd
  have snd := congrArg Prod.snd fwd
  dsimp only at fst snd
  rw [fst] at low
  rw [snd] at high
  have res := undoPair (can (k+h+j) (by omega)) (undoPower lt root) low high
  change (NTTStage.pairs true h iw).eval q z i ≡ _ [MOD q]
  have a := congrArg Prod.fst rev
  have b := congrArg Prod.snd rev
  dsimp only at a b
  rcases which with rfl|rfl
  · rw [a]
    exact res.1
  · rw [b]
    exact res.2

private theorem undoLevels {q bits psi : Nat} (levels : List Nat) (x : Nat → Nat)
    (hq : 0 < q) (root : psi^(2*2^bits) ≡ 1 [MOD q])
    (hl : ∀ l ∈ levels, l < bits) (can : ∀ i < 2^bits, x i < q) :
    let y := (levels.map (nttLevel false (2^bits) q psi)).foldl (NTTStage.eval q) x
    let z := (levels.reverse.map (nttLevel true (2^bits) q psi)).foldl (NTTStage.eval q) y
    ∀ i < 2^bits, z i ≡ 2^levels.length*x i [MOD q] := by
  induction levels generalizing x with
  | nil => simp [Nat.ModEq]
  | cons l levels ih =>
    have hd : 2*2^l ∣ 2^bits := by
      rw [Nat.mul_comm,← pow_succ]
      exact Nat.pow_dvd_pow 2 (hl l List.mem_cons_self)
    let y := (nttLevel false (2^bits) q psi l).eval q x
    have mid := ih y (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      (fun i _ => eval_lt _ x hq i)
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.foldl_append,
      List.foldl_cons,List.foldl_nil,List.length_cons,pow_succ]
    exact undoLevel x _ hd root can mid

theorem ntt_roundtrip {r : Arena} {m : ByteMemory} {bits a q psi invN : Nat}
    {buf : NTTBuffers} {x : Nat → Nat}
    (he : bits ≤ 10) (ha : r.Buffer a (2^bits)) (hq : 2*q < B) (hscale : invN < q)
    (root : psi^(2*2^bits) ≡ 1 [MOD q]) (scale : 2^bits*invN ≡ 1 [MOD q])
    (hx : HoldsArray m a (2^bits) x) (can : ∀ i < 2^bits, x i < q)
    (resident : ∀ s ∈ nttForward bits q psi ++ nttInverse bits q psi invN,
        buf.resident r m (2^bits) a q s) :
    let schedule := nttForward bits q psi ++ nttInverse bits q psi invN
    let out := schedule.foldl (nttWait buf a q) m
    NTTChain r (2^bits) a q buf m x schedule out ∧
      (∀ i < 2^bits, unpack out (a+8*i) 8 = x i) ∧ UnchangedOutside m out a (2^bits) := by
  obtain ⟨run,read,frame⟩ := ntt_forward_inverse he ha hq hscale hx can resident
  refine ⟨run,?_,frame⟩
  intro i hi
  have pos : 0 < q := by omega
  let n := 2^bits
  let twisted := fun i => x i * (psi^i % q) % q
  let fwd := (nttSpans false bits q psi).foldl (NTTStage.eval q) twisted
  let z := (nttSpans true bits q psi).foldl (NTTStage.eval q) fwd
  have mid := undoLevels (List.range bits).reverse twisted pos root
    (by simp) (fun j _ => Nat.mod_lt _ pos) i hi
  rw [List.reverse_reverse,List.length_reverse,List.length_range] at mid
  change z i ≡ n*twisted i [MOD q] at mid
  have scaled : z i * invN % q ≡ x i * (psi^i % q) [MOD q] := by
    apply ((Nat.mod_modEq _ _).trans (mid.mul_right invN)).trans
    rw [Nat.mul_right_comm]
    exact (scale.mul_right _).trans (by rw [Nat.one_mul]; exact Nat.mod_modEq _ _)
  rw [read i hi]
  simp only [nttForward,nttInverse,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change z i * invN % q * (psi^((2*n-i)%(2*n))%q) % q = x i
  apply Nat.ModEq.eq_of_lt_of_lt _ (Nat.mod_lt _ pos) (can i hi)
  apply ((Nat.mod_modEq _ _).trans (scaled.mul_right _)).trans
  rw [Nat.mul_assoc]
  exact ((undoPower (by omega : i < 2*n) root).mul_left (x i)).trans (by rw [Nat.mul_one])

#print axioms ntt_roundtrip
end ExpLUT
