import ExpLUT.DenseHistory

/-! A streaming footprint check inside real Lachesis replay. The checker
does not buffer instruction traces. A successful computation supplies the
existential trace for the publication proof by induction on the fuel. -/

namespace ExpLUT
open LachesisReplayLink
namespace Dense

def ownsByte (out : List PEArray) (n i x : Nat) : Bool :=
  decide (i < n) && out.any fun a =>
    decide (i < a.count ∧ a.base+i*a.stride ≤ x ∧ x < a.base+i*a.stride+a.width)

/-- A read is permitted in the lane's output or outside the mutable fields.
Use the containing slot to exclude only the written part of a strided field. -/
def outside (a : PEArray) (x : Nat) :=
  decide (x < a.base ∨ a.limit ≤ x ∨ a.width ≤ (x-a.base)%a.stride)

def readsByte (out : List PEArray) (n i x : Nat) : Bool :=
  decide (i < n) && (ownsByte out n i x || out.all (fun a => outside a x))

private theorem owns_ok {out n i x} (ok : ownsByte out n i x) : peOwn out n i x := by
  simpa [ownsByte,peOwn,PEArray.owns,List.any_eq_true] using ok

private theorem outside_ok {a : PEArray} {x i} (width : a.width ≤ a.stride)
    (ok : outside a x) (slot : a.owns i x) : False := by
  obtain ⟨count,lo,hi⟩ := slot
  have le := Nat.mul_le_mul_right a.stride count
  rw [Nat.succ_mul] at le
  have mod : (x-a.base)%a.stride = x-a.base-i*a.stride := by
    have eq : x-a.base = (x-a.base-i*a.stride) + i*a.stride := by omega
    calc
      _ = ((x-a.base-i*a.stride)+i*a.stride)%a.stride := congrArg (· % a.stride) eq
      _ = _ := by rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  have off : x < a.base ∨ a.limit ≤ x ∨ a.width ≤ (x-a.base)%a.stride :=
    of_decide_eq_true ok
  unfold PEArray.limit at off
  omega

private theorem reads_ok {out n i x} (alloc : PEAllocation world out)
    (ok : readsByte out n i x) : peRead out n i x := by
  simp only [readsByte,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,List.all_eq_true] at ok
  refine ⟨ok.1,ok.2.imp owns_ok ?_⟩
  intro outsideAll j own
  obtain ⟨_,a,ha,slot⟩ := own
  exact outside_ok (alloc.room a ha).2.2 (outsideAll a ha) slot

def checkByte (h : Heap) (d i : Nat) (allow : Nat → Nat → Bool) : RawLoc → Bool
  | .heap k j => match h[k]? with
    | none => false
    | some a => decide (j < a.size) && allow k j
  | .byte _ place _ => decide (place = privatePlace d i)
  | _ => false

def checkLoad (h : Heap) (d i : Nat) (allow : Nat → Nat → Bool) (x : RawLoc) :=
  (x matches .byte _ none _) || checkByte h d i allow x

def checkEvent (h : Heap) (d i : Nat) (write read : Nat → Nat → Bool) : RawEvent → Bool
  | .exit => true
  | .acc ⟨ls,.read .weak .ret (.num _)⟩ => ls.all (checkLoad h d i read)
  | .acc ⟨ls,.write .weak _⟩ => ls.all (checkByte h d i write)
  | _ => false

private theorem byte_ok {h d i x} {a : Nat → Nat → Bool} {r : Nat → Nat → Prop}
    (sound : ∀ k j, a k j → r k j) (ok : checkByte h d i a x) :
    ByteOK h d i r x := by
  cases x <;> simp [checkByte,ByteOK] at ok ⊢
  · exact ok
  · split at ok
    · contradiction
    next v hv =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨hj,ha⟩ := ok
      exact ⟨⟨v,hv,hj⟩,sound _ _ ha⟩

private theorem event_ok {h d i e} {w r : Nat → Nat → Bool} {W R : Nat → Nat → Prop}
    (write : ∀ k j, w k j → W k j) (read : ∀ k j, r k j → R k j)
    (ok : checkEvent h d i w r e) : AccessOK h d i W R e := by
  unfold checkEvent at ok
  split at ok
  · exact .exit
  · apply AccessOK.load
    intro x hx
    have pass := List.all_eq_true.mp ok x hx
    simp only [checkLoad,Bool.or_eq_true] at pass
    rcases pass with param|byte
    · split at param
      · exact Or.inl ⟨_,_,rfl⟩
      · contradiction
    · exact Or.inr (byte_ok read byte)
  · exact .store fun x hx => byte_ok write (List.all_eq_true.mp ok x hx)
  · contradiction

end Dense

namespace Checked
open Lachesis Lachesis.Front Replay ExpLUT.Dense

def drive (accept : RawEvent → Bool) (e : E) (init : Loc → Val)
    (code : Array (Guard Reg × Instr Reg)) : Nat → Replay.Frame → Bytes → Option Replay.Result
  | 0, _, _ => none
  | fuel+1, f, m =>
    match code[f.pc]? with
    | none => none
    | some (g,i) =>
      match Replay.issue e init m f g i with
      | none => none
      | some q =>
        if q.out.own.flatten.all accept then
          match publish init m q.out with
          | none => none
          | some n =>
            if q.out = done then some ⟨q.next,n⟩ else drive accept e init code fuel q.next n
        else none

private theorem drive_ok {accept e init fuel f m r}
    (h : drive accept e init e.code.toArray fuel f m = some r) :
    Replay.drive e init e.code.toArray fuel f m = .ok r ∧
    ∃ rs : List RawStep,
      Run e (f.view e) (rs ++ [done]) (r.frame.view e) ∧
      RunBy (fun a out b => a.fault = false ∧ Valid e a out b ∧ Forced e a out b (input e a))
        (f.view e) (rs ++ [done]) (r.frame.view e) ∧
      (rs ++ [done]).foldlM (publish init) m = some r.bytes ∧
      (r.frame.view e).pc = e.code.length ∧ (r.frame.view e).fault = false ∧
      ∀ s ∈ rs, ∀ ev ∈ s.own.flatten, accept ev = true := by
  induction fuel generalizing f m with
  | zero => simp [drive] at h
  | succ fuel ih =>
    rw [drive] at h
    split at h
    · contradiction
    next g i fetch =>
      split at h
      · contradiction
      next q issued =>
        rw [Replay.drive,fetch]
        simp only [issued]
        have valid : Valid e (f.view e) q.out (q.next.view e) := by
          unfold Valid
          rw [List.getElem?_toArray] at fetch
          change e.code[f.pc]? = _ at fetch
          rw [show (f.view e).pc = f.pc from rfl,fetch]
          exact q.legal
        have det : Forced e (f.view e) q.out (q.next.view e) (input e (f.view e)) := by
          intro z u v same
          rw [List.getElem?_toArray] at fetch
          unfold Valid at v
          unfold input at same
          rw [show (f.view e).pc = f.pc from rfl,fetch] at v same
          obtain ⟨c,hc⟩ := v
          exact q.unique c z u hc same
        split at h
        next passed =>
          split at h
          · contradiction
          next n write =>
            rw [write]
            split at h
            next stop =>
              cases h
              simp only [stop,ite_true]
              rw [stop] at valid det write
              exact ⟨trivial,[],⟨_,valid,rfl⟩,⟨_,⟨rfl,valid,det⟩,rfl⟩,by simp [write],
                q.terminal stop,rfl,by simp⟩
            next cont =>
              obtain ⟨exec,rs,run,force,mem,pc,clean,rest⟩ := ih h
              refine ⟨by simpa [cont] using exec,q.out::rs,⟨_,valid,run⟩,
                ⟨_,⟨rfl,valid,det⟩,force⟩,?_,pc,clean,?_⟩
              · simp only [List.cons_append,List.foldlM_cons,write]
                exact mem
              · intro s hs
                rcases List.mem_cons.mp hs with rfl|hs
                · exact List.all_eq_true.mp passed
                · exact rest s hs
        · contradiction

def serial (b : Batch) (h : Heap) (accept : Nat → RawEvent → Bool) :
    List Nat → Bytes → Option Bytes
  | [], m => some (heapOnly m)
  | i::is,m =>
    if i < b.grid*b.dim then
      let e := b.env h i
      match drive (accept i) e (b.init h) e.code.toArray b.fuel {pc := e.entry} m with
      | none => none
      | some r => serial b h accept is r.bytes
    else none

private theorem serial_ok {b : Batch} {h : Heap} {accept : Nat → RawEvent → Bool} {is m n} {policy : Policy}
    (own : ∀ i k j, policy.writes i k j → policy.touches i k j)
    (sound : ∀ i e, accept i e = true →
      AccessOK h b.dim i (policy.writes i) (policy.touches i) e)
    (ok : serial b h accept is m = some n) :
    Replay.serial b h is m = .ok n ∧
    ExpLUTReplay.Transfer.Source (machine b h policy) is m n := by
  induction is generalizing m with
  | nil =>
    rw [serial] at ok
    cases ok
    exact ⟨rfl,.wait _⟩
  | cons i is ih =>
    rw [serial] at ok
    split at ok
    next hi =>
      dsimp only at ok
      split at ok
      · contradiction
      next r pass =>
        obtain ⟨exec,rs,run,force,mem,pc,clean,all⟩ := drive_ok pass
        have ctl : controlAt (b.env h i) (rs ++ [done]) r.frame := by
          unfold LachesisReplayLink.controlAt
          simpa [Replay.Frame.view,Env.start] using And.intro run (And.intro force (And.intro pc clean))
        obtain ⟨t,cert,commit⟩ := dense_project_trace (p := policy) own ctl
          (fun s hs e he => sound i e (all s hs e he)) mem
        obtain ⟨tail,src⟩ := ih ok
        refine ⟨?_,.next t hi cert commit src⟩
        rw [Replay.serial,ite_eq_left hi,lane,exec]
        exact tail
    · contradiction

def grid (b : Batch) (h : Heap) (out : List PEArray) (n : Nat) (m : Bytes) :=
  serial b h (fun i => checkEvent h b.dim i
    (fun k j => ownsByte out n i (absAddr h k j))
    (fun k j => readsByte out n i (absAddr h k j))) b.order m

def decoder (b : Batch) (h : Heap) (m : Bytes) :=
  serial b h (fun i => checkEvent h b.dim i
    (fun _ _ => i == 0) (fun _ _ => i == 0)) b.order m

end Checked

theorem checked_grid {b : Replay.Batch} {s : Shape} {h st p op count m n}
    (profile : s.dense) (room : Dense.Room p s st op count) (nd : b.order.Nodup)
    (pass : Checked.grid b h (Dense.targets p s st op count) count m = some n) :
    Replay.serial b h b.order m = .ok n ∧ ∃ policy, LachesisReplayLink.Result b h policy m n := by
  have alloc := dense_allocated profile room
  let policy := arrays h s op count (Dense.destination p s st op) Dense.world alloc
  have own : ∀ i k j, policy.writes i k j → policy.touches i k j :=
    fun _ _ _ w => ⟨w.1,Or.inl w⟩
  obtain ⟨exec,src⟩ := Checked.serial_ok own (fun _ _ => Dense.event_ok
    (fun _ _ => Dense.owns_ok) (fun _ _ => Dense.reads_ok alloc)) pass
  exact ⟨exec,policy,replay_of_source nd src⟩

theorem checked_decoder {b : Replay.Batch} {h m n}
    (order : b.order = List.range 32) (pass : Checked.decoder b h m = some n) :
    Replay.serial b h b.order m = .ok n ∧ LachesisReplayLink.Result b h single m n := by
  obtain ⟨exec,src⟩ := Checked.serial_ok (policy := single) (fun _ _ _ w => w)
    (fun _ _ => Dense.event_ok (fun _ _ => eq_of_beq) (fun _ _ => eq_of_beq)) pass
  exact ⟨exec,replay_of_source (by rw [order]; exact List.nodup_range) src⟩

namespace Checked
open ExpLUT.Dense

def roomOK (p : Layout) (s : Shape) (st : Stage) (op : Work) (n : Nat) :=
  (targets p s st op n).all (fun a => decide (a.limit ≤ B)) &&
  match op with
  | .sample => decide (status p s + 20 ≤ keyAnchor p s ∨
      keyAnchor p s + 4*anchor s ≤ drawBase p s)
  | _ => true

private theorem room_ok {p s st op n} (ok : roomOK p s st op n) : Room p s st op n := by
  obtain ⟨r,v⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨fun a ha => of_decide_eq_true (List.all_eq_true.mp r a ha),
    by rintro rfl; exact of_decide_eq_true v⟩

def job (p : Plan) (s : Shape) (m : Memory) : Job → Option Memory
  | (_, .host op) => host p.toLayout s m op
  | (st, .grid op n) => do
    let (k,ws) ← packet p.toLayout s st m op
    let b := batch p k ws n
    guard (ws.all (· < B) && b.accepted p.heap && roomOK p.toLayout s st op n)
    grid b p.heap (targets p.toLayout s st op n) n m

def executePrefix (p : Plan) (s : Shape) : Option Memory := do
  guard ((← readNat (Replay.snapshot p.heap {}) p.key 4) == s.steps)
  let m ← (beforeDecode s).foldlM (job p s) {}
  guard (Replay.rowsReady p.heap m (16*s.limbs) (phaseBase p.toLayout s m))
  return m

private theorem fold_ok {p : Plan} {s : Shape} {js m n}
    (profile : s.dense) (pass : List.foldlM (job p s) m js = some n) :
    List.foldlM (stepJob p s) m js = some n ∧ SafeSteps p s js m n := by
  induction js generalizing m with
  | nil =>
    have same : m = n := Option.some.inj pass
    subst n
    exact ⟨rfl,.nil _⟩
  | cons j js ih =>
    rw [List.foldlM_cons] at pass ⊢
    obtain ⟨st,a⟩ := j
    cases a with
    | host op =>
      cases hostOk : host p.toLayout s m op with
      | none => simp [job,hostOk] at pass
      | some u =>
        obtain ⟨exec,safe⟩ := ih (m := u) (by simpa [job,hostOk] using pass)
        exact ⟨by simpa [stepJob,hostOk] using exec,.cpu hostOk safe⟩
    | grid op size =>
      cases pkt : packet p.toLayout s st m op with
      | none => simp [job,pkt] at pass
      | some pair =>
        obtain ⟨k,ws⟩ := pair
        let b := batch p k ws size
        have eb : batch p k ws size = b := rfl
        cases test : grid b p.heap (targets p.toLayout s st op size) size m with
        | none => simp [job,pkt,eb,test,guard] at pass
        | some u =>
          simp [job,pkt,eb,test,guard] at pass
          split at pass
          next valid =>
            obtain ⟨ser,cert⟩ := checked_grid profile (room_ok valid.2) List.nodup_range test
            obtain ⟨exec,safe⟩ := ih pass
            exact ⟨by simpa [stepJob,pkt,eb,ser,guard,ite_eq_left valid.1.1,valid.1.2,Except.toOption] using exec,
              .gpu pkt (replay_admits valid.1.2) (replay_publish ser) cert safe⟩
          · contradiction

end Checked

/-- There is no separate footprint hypothesis in this version. Success of
the instrumented execution proves success of the original executable on
exactly the same final hash map and certifies every GPU node. -/
theorem checked_prefix {p : Dense.Plan} {s : Shape} {n : Memory}
    (profile : s.dense) (pass : Checked.executePrefix p s = some n) :
    Dense.executePrefix p s = some n ∧ SafeSteps p s (Dense.beforeDecode s) {} n := by
  cases v : Dense.readNat (Replay.snapshot p.heap {}) p.key 4 with
  | none => simp [Checked.executePrefix,v] at pass
  | some j =>
    by_cases hj : j = s.steps
    · cases h : (Dense.beforeDecode s).foldlM (Checked.job p s) {} with
      | none => simp [Checked.executePrefix,v,hj,h,guard] at pass
      | some u =>
        obtain ⟨exec,safe⟩ := Checked.fold_ok profile h
        simp [Checked.executePrefix,v,hj,h,guard] at pass
        split at pass
        next ready =>
          cases pass
          exact ⟨by simp [Dense.executePrefix,v,hj,exec,guard,ready],safe⟩
        · contradiction
    · simp [Checked.executePrefix,v,hj,guard] at pass

namespace Checked

def decoderBatch (p : Dense.Plan) (s : Shape) (m : Memory) (d : Lachesis.Front.KDecoded) :
    Replay.Batch :=
  ⟨d,[(Dense.phase p.toLayout s m).packed,1],1,32,List.range 32,p.fuel⟩

def run (p : Dense.Plan) (s : Shape) (d : Lachesis.Front.KDecoded) :
    Option (Memory × Memory) := do
  let m ← executePrefix p s
  let b := decoderBatch p s m d
  guard (b.accepted p.heap)
  let n ← decoder b p.heap m
  return (m,n)

end Checked

/-- Successful instrumented execution including the decoder yields the
original serial executions and a composed concrete history for arbitrary
per-grid and decoder permutations. Both boundaries preserve all bytes. -/
theorem checked_full {p : Dense.Plan} {s : Shape} {d : Lachesis.Front.KDecoded} {m n : Memory}
    (profile : s.dense) (pass : Checked.run p s d = some (m,n)) :
    let b := Checked.decoderBatch p s m d
    Dense.executePrefix p s = some m ∧ (b.launch p.heap).Admits d ∧
    Replay.serial b p.heap b.order m = .ok n ∧
    SafeSteps p s (Dense.beforeDecode s) {} m ∧ Result b p.heap single m n ∧
    ∀ (orders : Dense.Orders) (last : List Nat), b.order.Perm last →
      ∃ x y, Dense.Permuted p s orders (Dense.beforeDecode s) {} x ∧
        Dense.phase p.toLayout s x = Dense.phase p.toLayout s m ∧
        Replay.Published (Checked.decoderBatch p s x d) p.heap last x y ∧
        rep x = rep m ∧ rep y = rep n ∧
        Replay.stored p.heap y = Replay.stored p.heap n ∧
        Replay.snapshot p.heap y = Replay.snapshot p.heap n := by
  cases start : Checked.executePrefix p s with
  | none => simp [Checked.run,start] at pass
  | some a =>
    let b := Checked.decoderBatch p s a d
    have eb : Checked.decoderBatch p s a d = b := rfl
    by_cases valid : b.accepted p.heap = true
    · cases endRun : Checked.decoder b p.heap a with
      | none => simp [Checked.run,start,eb,valid,guard,endRun] at pass
      | some c =>
        simp [Checked.run,start,eb,valid,guard,endRun] at pass
        obtain ⟨rfl,rfl⟩ := pass
        obtain ⟨exec,safe⟩ := checked_prefix profile start
        obtain ⟨ser,res⟩ := checked_decoder (b := b) rfl endRun
        refine ⟨exec,replay_admits valid,ser,safe,res,?_⟩
        intro orders last perm
        obtain ⟨x,path,mid,_,_,phase⟩ := dense_reorder safe orders
        obtain ⟨y,pub,eq⟩ := replay_rebase res perm mid
        have same : Checked.decoderBatch p s x d = b := by
          unfold b Checked.decoderBatch
          rw [phase]
        rw [← same] at pub
        exact ⟨x,y,path,phase,pub,mid,eq,replay_observe p.heap eq⟩
    · simp [Checked.run,start,eb,valid,guard] at pass

#print axioms checked_full

#print axioms checked_prefix

#print axioms checked_grid
#print axioms checked_decoder
end ExpLUT
