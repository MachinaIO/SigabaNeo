import ExpLUT.HelperSuccess

/-! Grid induction for in-place helper addition. An unvisited lane still sees its
own original slot. All other inputs are exterior to the destination. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
namespace Helper

structure Grid where
  L : Nat
  ring : Nat
  src : Nat
  product : Nat
  dst : Nat
  online : Bool
  count : Nat
  q : Nat → Nat
  root : Nat → Nat
  scale : Nat → Nat
  x : Nat → Nat → Nat → Nat
  helper : Nat → Nat → Nat → Nat → Nat
  old : Nat → Nat → Nat → Nat

def Grid.lane (g : Grid) (i : Nat) : Lane :=
  ⟨g.L,g.ring,g.src,g.product,g.dst,g.online,g.count,i,g.q,g.root,g.scale,g.x i,g.helper i,g.old i⟩

def Grid.batch (g : Grid) (fuel : Nat) := (g.lane 0).batch fuel
def Grid.out (g : Grid) := (g.lane 0).out

structure Grid.Inputs (g : Grid) (h : Heap) (u : ByteMemory) : Prop where
  shape : g.L = 4 ∨ g.L = 7
  fits : (g.lane 0).Fits
  count : g.count+31 < 2^31
  lanes : ∀ i < g.count, (g.lane i).Eligible h u

def Grid.Exterior (g : Grid) (u v : ByteMemory) :=
  ∀ x, x < g.dst ∨ g.dst+g.count*bytes g.L ≤ x → v x = u x

def Grid.value (g : Grid) (i y : Nat) := byteOf ((g.lane i).output (y/8)) (y%8)

def Grid.Output (g : Grid) (u v : ByteMemory) :=
  g.Exterior u v ∧ ∀ i < g.count, ∀ y < bytes g.L,
    v (g.dst + i*bytes g.L + y) = some (g.value i y)

def Grid.Published (g : Grid) (fuel : Nat) (h : Heap) (m n : Bytes) :=
  let b := g.batch fuel
  b.accepted h ∧ Checked.grid b h g.out g.count m = some n ∧
  Replay.serial b h b.order m = .ok n ∧ (∃ policy, LachesisReplayLink.Result b h policy m n) ∧
  Fresh n ∧ g.Output (snapshot h m) (snapshot h n)

variable {g : Grid} {h : Heap} {m n : Bytes} {u v : ByteMemory} {i fuel : Nat}

private theorem transport (inputs : g.Inputs h u) (hi : i < g.count)
    (same : g.Exterior u v)
    (own : ∀ y < bytes g.L, v (g.dst+i*bytes g.L+y) = u (g.dst+i*bytes g.L+y)) : (g.lane i).Eligible h v := by
  let p := g.lane i
  obtain ⟨ok,data,aligned,room⟩ := inputs.lanes i hi
  refine ⟨ok,?_,aligned,room⟩
  have move {a b k w} (apart : p.Apart b k) (lo : b ≤ a) (high : a+8 ≤ b+k)
      (holds : WordAt u a w) : WordAt v a w := by
    intro t ht
    apply Eq.trans (same _ ?_) (holds t ht)
    change b+k ≤ g.dst ∨ g.dst+g.count*bytes g.L ≤ b at apart
    omega
  have size : (g.lane i).L ≤ 7 := by rcases ok.shape with hl|hl <;> omega
  refine ⟨data.ring,data.src,data.mat,data.ringApart,data.srcApart,data.matApart,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    exact move data.ringApart (by omega) (by omega) (data.modulus j hj)
  · intro j hj
    exact move data.ringApart (by omega) (by unfold reciprocal; split <;> omega) (data.inverse j hj)
  · intro j hj
    exact move data.ringApart (by omega) (by unfold residue; split <;> omega) (data.rem j hj)
  · intro k hk j hj z hz
    exact move (data.srcApart k hk) (by omega) (by omega) (data.input k hk j hj z hz)
  · intro k hk z hz
    exact move (data.matApart k hk) (by omega) (by omega) (data.matrix k hk z hz)
  · intro j hj z hz
    exact move data.ringApart (by unfold Lane.rootAt; split <;> omega)
      (by unfold Lane.rootAt; split <;> omega) (data.root j hj z hz)
  · intro j hj z hz
    exact move data.ringApart (by unfold Lane.rootAt; split <;> omega)
      (by unfold Lane.rootAt; split <;> omega) (data.shoup j hj z hz)
  · intro onl j hj z hz a ha
    apply Eq.trans _ (data.prior onl j hj z hz a ha)
    rw [Nat.add_assoc]
    apply own
    change j < g.L at hj
    unfold bytes Switch.bytes; omega

private theorem slotLT {i j : Nat} (g : Grid) (hij : i < j) :
    g.dst+i*bytes g.L+bytes g.L ≤ g.dst+j*bytes g.L := by
  have := Nat.mul_le_mul_right (bytes g.L) hij
  rw [Nat.succ_mul] at this
  omega

private theorem exterior (g : Grid) (i : Nat) (u : ByteMemory) :
    g.Exterior u ((g.lane i).result u) := by
  intro x hx
  unfold Lane.result
  split
  next hi =>
    have le := slotLT g (show i < g.count from hi)
    rw [Lane.place,ite_eq_right]
    change ¬(g.dst+i*bytes g.L+8*0 ≤ x ∧ x < g.dst+i*bytes g.L+8*(0+words g.L))
    unfold bytes Switch.bytes words Switch.words at *
    omega
  next => rfl

private theorem point (g : Grid) (i : Nat) (u : ByteMemory) {j y}
    (hj : j < g.count) (hy : y < bytes g.L) :
    let a := g.dst+j*bytes g.L+y
    (g.lane i).result u a = if j = i then some (g.value j y) else u a := by
  dsimp only
  rw [Lane.result]
  change (if i < g.count then (g.lane i).place u 0 (words g.L) else u) _ = _
  by_cases eq : j = i
  · subst i
    rw [ite_eq_left hj,Lane.place,ite_eq_left (by
      change g.dst+j*bytes g.L+8*0 ≤ _ ∧ _ < g.dst+j*bytes g.L+8*(0+words g.L)
      unfold bytes Switch.bytes words Switch.words at *
      omega),ite_eq_left rfl]
    change some (byteOf ((g.lane j).output
      ((g.dst+j*bytes g.L+y-(g.dst+j*bytes g.L))/8))
      ((g.dst+j*bytes g.L+y-(g.dst+j*bytes g.L))%8)) = _
    rw [Nat.add_sub_cancel_left]
    rfl
  rw [ite_eq_right eq]
  split
  · rw [Lane.place,ite_eq_right]
    change ¬(g.dst+i*bytes g.L+8*0 ≤ _ ∧ _ < g.dst+i*bytes g.L+8*(0+words g.L))
    rcases Nat.lt_or_gt_of_ne eq with h|h
    · have := slotLT g h; unfold bytes Switch.bytes words Switch.words at *; omega
    · have := slotLT g h; unfold bytes Switch.bytes words Switch.words at *; omega
  · rfl

def Grid.allow (g : Grid) (h : Heap) (i : Nat) := (g.lane i).accept h

private theorem serial (inputs : g.Inputs h u) (fresh : Fresh m)
    (unchanged : g.Exterior u (snapshot h m)) (fuelOK : 10550000 ≤ fuel)
    (is : List Nat) (nodup : is.Nodup)
    (own : ∀ j ∈ is, j < g.count → ∀ y < bytes g.L,
       snapshot h m (g.dst+j*bytes g.L+y) = u (g.dst+j*bytes g.L+y))
    (range : ∀ i ∈ is, i < (g.count+31)/32*32) :
    ∃ n, Checked.serial (g.batch fuel) h (g.allow h) is m = some n ∧ Fresh n ∧
      g.Exterior (snapshot h m) (snapshot h n) ∧
      ∀ j < g.count, ∀ y < bytes g.L, let a := g.dst+j*bytes g.L+y
        snapshot h n a = if j ∈ is then some (g.value j y) else snapshot h m a := by
  induction is generalizing m with
  | nil =>
    obtain ⟨fr,_,eq⟩ := replay_wait h m
    exact ⟨_,rfl,fr,fun x _ => congrFun eq x,by simp [eq]⟩
  | cons i is ih =>
    obtain ⟨absent,tailND⟩ := List.nodup_cons.mp nodup
    have inside := range i List.mem_cons_self
    obtain ⟨r,⟨f,run,_⟩,rf,after⟩ := helper_success (p := g.lane i) inputs.shape inputs.fits
      inside inputs.count (fun hi => transport inputs hi unchanged (own i List.mem_cons_self hi)) fresh fuelOK
    have ext : g.Exterior (snapshot h m) (snapshot h r) := by rw [after]; exact exterior _ _ _
    obtain ⟨n,tail,fr,frame,cells⟩ := ih rf
      (fun x hx => (ext x hx).trans (unchanged x hx)) tailND (by
        intro j hj bound y hy
        have ne : j ≠ i := by intro eq; subst j; contradiction
        rw [after,point g i _ bound hy,ite_eq_right ne]
        exact own j (List.mem_cons_of_mem i hj) bound y hy) (fun j hj => range j (List.mem_cons_of_mem i hj))
    refine ⟨n,?_,fr,fun x hx => (frame x hx).trans (ext x hx),?_⟩
    · rw [Checked.serial,ite_eq_left (show i < (g.batch fuel).grid*(g.batch fuel).dim from inside)]
      let p := g.lane i
      let e := p.env h
      change (match Checked.drive (p.accept h) e (p.init h) e.code.toArray fuel {pc := e.entry} m with
        | none => none
        | some res => Checked.serial _ _ _ _ res.bytes) = _
      rw [run]
      exact tail
    · intro j hj y hy
      dsimp only
      rw [cells j hj y hy,after,point g i _ hj hy]
      simp only [List.mem_cons]
      split_ifs <;> first | rfl | tauto

private theorem admission (fit : (g.lane 0).Fits) (positive : 0 < g.count) (heaps : heapOK h) :
    (g.batch fuel).accepted h = true := by
  let p := g.lane 0
  have packed : p.packed < 256^40 := by
    change p.Fits at fit
    have small : p.online.toNat ≤ 1 := by cases p.online <;> decide
    unfold Lane.packed
    unfold Lane.Fits at fit
    unfold B at *
    omega
  have small : p.count < 2^31 := fit.2.2.2.2
  simp only [Batch.accepted,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨?_,rfl⟩,?_⟩,heaps⟩,rfl⟩,?_⟩,rfl⟩
  · change decide ((p.count+31)/32 < 2^31 ∧ 32 ≤ 1024) = true
    apply decide_eq_true; omega
  · change (decide (p.packed < 256^40) && (decide (p.count < 256^4) && true)) = true
    rw [decide_eq_true packed,decide_eq_true (by omega : p.count < 256^4)]
    rfl
  · change ((PTX.checkLaunchDirectives [] {grid := ((p.count+31)/32,1,1),block := (32,1,1),cluster := some (1,1,1)}).toOption == some (1,1,1)) = true
    have nz : (p.count+31)/32 ≠ 0 := by change 0 < p.count at positive; omega
    simp [PTX.checkLaunchDirectives,PTX.vol,nz,Nat.mod_one]
    rfl

end Helper
open Helper

theorem helper_grid {g : Grid} {h : Heap} {m : Bytes} {fuel : Nat}
    (inputs : g.Inputs h (snapshot h m)) (fresh : Fresh m)
    (fuelOK : 10550000 ≤ fuel) :
    ∃ n, Checked.grid (g.batch fuel) h g.out g.count m = some n ∧
      Fresh n ∧ g.Output (snapshot h m) (snapshot h n) := by
  obtain ⟨n,run,fr,ext,all⟩ := Helper.serial inputs fresh (fun _ _ => rfl) fuelOK
    (List.range ((g.count+31)/32*32)) List.nodup_range (fun _ _ _ _ _ => rfl) (fun _ hi => List.mem_range.mp hi)
  refine ⟨n,run,fr,ext,?_⟩
  intro i hi y hy
  rw [all i hi y hy,ite_eq_left (List.mem_range.mpr (by omega))]

#print axioms helper_grid

/-- Branch routing and the helper source come from the selected production stage.
The functions supply values of allocated input words, including the online prior. -/
def Dense.helperGrid (p : Dense.Layout) (s : Shape) (st : Stage) (t e n : Nat)
    (q root scale : Nat → Nat) (x old : Nat → Nat → Nat → Nat)
    (helper : Nat → Nat → Nat → Nat → Nat) : Grid :=
  let online := match st with | .dec => true | _ => false
  let shift := if e = 3 then 2 else e
  let src := if online then Dense.ctInit p s + shift*Dense.row s else Dense.pkInit p s + shift*Dense.matrix s
  let dst := if online then p.online + (1+e)*Dense.row s else p.branches + e*Dense.matrix s
  ⟨s.limbs,p.cfg,src,Dense.gate p s t e + Dense.matrix s,dst,online,n,q,root,scale,x,helper,old⟩

theorem dense_helper {p : Dense.Plan} {s : Shape} {m : Bytes} {st : Stage} {t e n : Nat}
    {q root scale : Nat → Nat} {x old : Nat → Nat → Nat → Nat}
    {helper : Nat → Nat → Nat → Nat → Nat}
    (profile : s.dense) (body : p.kernel .helper = kernel s.limbs)
    (heaps : heapOK p.heap) (fresh : Fresh m)
    (fuelOK : 10550000 ≤ p.fuel) (positive : 0 < n)
    (inputs : (Dense.helperGrid p.toLayout s st t e n q root scale x old helper).Inputs p.heap (snapshot p.heap m)) :
    ∃ r, Checked.job p s m (st,.grid (.helper t e) n) = some r ∧
      (Dense.helperGrid p.toLayout s st t e n q root scale x old helper).Published p.fuel p.heap m r := by
  let g := Dense.helperGrid p.toLayout s st t e n q root scale x old helper
  let ws := [g.ring,g.src,g.product,g.dst,g.online.toNat]
  have packet : Dense.packet p.toLayout s st m (.helper t e) = some (.helper,ws) := by
    rfl
  have batch : Dense.batch p .helper ws n = g.batch p.fuel := by
    rw [Dense.batch,body]
    rfl
  have fit : ws.all (· < B) = true := by
    have f : g.ring < B ∧ g.src < B ∧ g.product < B ∧ g.dst < B ∧ g.count < 2^31 := inputs.fits
    have small : g.online.toNat < B := by cases g.online <;> decide
    simp [ws,f.1,f.2.1,f.2.2.1,f.2.2.2.1,small]
  have admitted : (g.batch p.fuel).accepted p.heap = true := admission inputs.fits positive heaps
  have target : Dense.targets p.toLayout s st (.helper t e) n = g.out := rfl
  have limit : g.dst+n*bytes g.L ≤ B := by
    have a : (g.lane (n-1)).Ready := (inputs.lanes (n-1) (show n-1 < n by omega)).1
    have bound : g.dst+(n-1)*bytes g.L+bytes g.L ≤ B := a.dst
    rw [show n = n-1+1 by omega,Nat.succ_mul]
    omega
  have room : Dense.Room p.toLayout s st (.helper t e) n := by
    refine ⟨?_,by intro h; contradiction⟩
    rw [target]
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact limit
  have check : Checked.roomOK p.toLayout s st (.helper t e) n := by
    simp only [Checked.roomOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
    exact ⟨room.1,True.intro⟩
  obtain ⟨r,pass,fr,out⟩ := helper_grid (g := g) inputs fresh fuelOK
  have pass' : Checked.grid (g.batch p.fuel) p.heap (Dense.targets p.toLayout s st (.helper t e) n) n m =
      some r := pass
  obtain ⟨exec,result⟩ := checked_grid profile room (show (g.batch p.fuel).order.Nodup from
    List.nodup_range) pass'
  refine ⟨r,?_,admitted,pass,exec,result,fr,out⟩
  simp only [Checked.job,packet,Option.bind_eq_bind,Option.bind_some,batch,fit,admitted,check,Bool.and_self]
  exact pass'

#print axioms dense_helper
end ExpLUT
