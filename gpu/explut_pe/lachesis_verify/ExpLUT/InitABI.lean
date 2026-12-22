import ExpLUT.InitReplay

/-! Exact packet and byte ABI for the two dense instantiations. The last
two words of the encryption packet hold two u32s and a byte, respectively. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

inductive Task where
  | setup | companion | enc | key
  deriving DecidableEq, Repr

def Task.kind : Task → Dense.Kind
  | .setup => .setup | .companion => .companion | .enc => .enc | .key => .keyGen
def Task.op : Task → Work
  | .setup => .setup | .companion => .companion | .enc => .enc | .key => .keyGen

structure Mode where
  task : Task
  wide : Bool
  deriving DecidableEq, Repr

def Mode.L (a : Mode) := if a.wide then 7 else 4
def Mode.rows (a : Mode) := if a.wide then 126 else 24
def Mode.n (a : Mode) :=
  let t := 3*a.L
  match a.task with
  | .setup | .enc => a.rows+t
  | .companion => 4*(2*t)*t*2
  | .key => 4

theorem Mode.size (a : Mode) : 0 < a.n ∧ a.n + 31 < 2^31 := by
  rcases a with ⟨t,b⟩; cases t <;> cases b <;> decide

def Mode.name (a : Mode) :=
  "_ZN6explut2pe7executeINS0_2PEILi" ++ (if a.wide then "7ELi126EE" else "4ELi24EE") ++
  (match a.task with
   | .setup => "7peSetup" | .companion => "11peCompanion" | .enc => "5peEnc"
   | .key => "8peKeyGen") ++ "EEEvT_i"

def Mode.depot (a : Mode) :=
  "__local_depot" ++ match a.task with
  | .setup => if a.wide then "14" else "0"
  | .companion => if a.wide then "25" else "11"
  | .enc => if a.wide then "24" else "10"
  | .key => if a.wide then "22" else "8"

def Mode.bytes (a : Mode) := match a.task with
  | .setup => 5*256*a.L
  | .companion | .key => 7*256*a.L+128
  | .enc => 3*256*a.L+128

def Mode.kernel (a : Mode) (body : Code) : KDecoded :=
  { body, sregs := [.ntid .x,.ctaid .x,.tid .x],
    V := ⟨[⟨a.name ++ "_param_0", .param, 262144, if a.task = .enc then 48 else 32, 8, []⟩,
           ⟨a.name ++ "_param_1", .param, 524288, 4, 4, []⟩,
           ⟨a.depot, .local, 786432, a.bytes, if a = ⟨.setup,false⟩ then 8 else 16, []⟩]⟩,
    ext := none, dirs := [], peers := false, paired := false,
    warned := { uni := match a.task with | .setup => 2 | .enc => 4 | _ => 1 } }

structure Args where
  cfg : Nat
  pk : Nat
  third : Nat
  fourth : Nat
  x : Bool
  y : Bool
  msg : Bool

def Args.fits (p : Args) := p.cfg < B ∧ p.pk < B ∧ p.third < B ∧ p.fourth < B
def Args.words (p : Args) (t : Task) :=
  [p.cfg,p.pk,p.third,p.fourth] ++
    (if t = .enc then [p.x.toNat+2^32*p.y.toNat,p.msg.toNat] else [])

def Task.args (t : Task) (p : Dense.Layout) : Args :=
  ⟨p.cfg,p.pk,match t with | .setup => p.master | .key => p.key | _ => p.ct,
    match t with | .setup => p.left | .key => p.sample | _ => p.secret, p.x₀,p.x₁,p.msg⟩

theorem packet (t : Task) (p : Dense.Layout) (s : Shape) (st : Stage) (m : Bytes) :
    Dense.packet p s st m t.op = some (t.kind,(t.args p).words t) := by cases t <;> rfl

def Mode.batch (a : Mode) (p : Args) (body : Code) (fuel : Nat) : Batch :=
  ⟨a.kernel body,[Dense.pack (p.words a.task),a.n],(a.n+31)/32,32,
    List.range ((a.n+31)/32*32),fuel⟩

def Mode.world (a : Mode) (p : Args) (body : Code) (h : Heap) (out : List PEArray)
    (i : Nat) (m : Bytes) : World :=
  let b := a.batch p body 0
  ⟨b.env h i,b.init h,Dense.checkEvent h 32 i
    (fun k j => Dense.ownsByte out a.n i (absAddr h k j))
    (fun k j => Dense.readsByte out a.n i (absAddr h k j)),m⟩

def chunk (name : String) (off k : Nat) : List Loc :=
  (List.range k).map fun j => .byte name none (off+j)

def Mode.at0 (a : Mode) := chunk (a.name ++ "_param_0")
def Mode.at1 (a : Mode) := chunk (a.name ++ "_param_1") 0 4

def Located (w : World) (k a v : Nat) :=
  ∃ ls, w.e.elems (.sp .param) k 1 a = some [ls] ∧ Param w k v ls

structure ABI (a : Mode) (p : Args) (w : World) : Prop where
  count : Located w 4 524288 a.n
  cfg : Located w 8 262144 p.cfg
  pk : Located w 8 262152 p.pk
  third : Located w 8 262160 p.third
  fourth : Located w 8 262168 p.fourth
  bits : a.task = .enc →
    w.e.elems (.sp .param) 4 2 262176 = some [a.at0 32 4,a.at0 36 4] ∧
    Param w 4 p.x.toNat (a.at0 32 4) ∧ Param w 4 p.y.toNat (a.at0 36 4) ∧
    w.e.elems (.sp .param) 1 4 262184 = some [a.at0 40 1,a.at0 41 1,a.at0 42 1,a.at0 43 1] ∧
    Param w 1 p.msg.toNat (a.at0 40 1) ∧ Param w 1 0 (a.at0 41 1) ∧
    Param w 1 0 (a.at0 42 1) ∧ Param w 1 0 (a.at0 43 1)

theorem Located.cycle {w k a v} (h : Located w k a v) (r : RF) (d : Nat) :
    Cycle w r (none,.ld .weak (.sp .param) k [d] (.imm a)) (put r d v) := by
  obtain ⟨_,loc,value⟩ := h
  exact scalar loc value

variable {a : Mode} {p : Args} {body : Code} {h : Heap} {out : List PEArray}
  {i : Nat} {m : Bytes}

private theorem byteSlice {n off k v : Nat} (eq : n / 2^(8*off) % 2^(8*k) = v)
    (j : Nat) (hj : j < k) : bits n (8*(off+j)) 8 = (byteOf v j).val := by
  change n / 2^(8*(off+j)) % 2^8 = v / 2^(8*j) % 2^8
  rw [Nat.mul_add,pow_add,← Nat.div_div_eq_div_mul,← eq,
    ← Nat.mod_mul_right_div_self _ (2^(8*j)) (2^8),
    ← Nat.mod_mul_right_div_self (_ % _) (2^(8*j)) (2^8)]
  rw [Nat.mod_mod_of_dvd _ (show 2^(8*j)*2^8 ∣ 2^(8*k) by
    rw [← pow_add]
    exact pow_dvd_pow 2 (by omega : 8*j+8 ≤ 8*k))]

private theorem word (fr : Fresh m) {n off k v : Nat} (name : String)
    (init : ∀ b, (a.world p body h out i m).init (.byte name none b) = .num (bits n (8*b) 8))
    (eq : n / 2^(8*off) % 2^(8*k) = v) :
    Param (a.world p body h out i m) k v (chunk name off k) := by
  have bound : v < 2^(8*k) := eq ▸ Nat.mod_lt _ (by simp)
  refine ⟨bound,?_,?_⟩
  · apply replay_read_bytes bound
    unfold chunk
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    change getByte _ m _ = _
    simp [getByte,fr name (off+j),init,byteSlice eq j (List.mem_range.mp hj),(byteOf v j).isLt]
  · simp [Mode.world,Dense.checkEvent,chunk,List.all_eq_true,Dense.checkLoad]

private theorem init0 (b : Nat) :
    (a.world p body h out i m).init (.byte (a.name ++ "_param_0") none b) =
    .num (bits (Dense.pack (p.words a.task)) (8*b) 8) := by
  rcases a with ⟨t,w⟩; cases t <;> cases w <;> rfl

private theorem init1 (b : Nat) :
    (a.world p body h out i m).init (.byte (a.name ++ "_param_1") none b) =
    .num (bits a.n (8*b) 8) := by
  rcases a with ⟨t,w⟩; cases t <;> cases w <;> rfl

theorem abi (fit : p.fits) (fr : Fresh m) : ABI a p (a.world p body h out i m) := by
  have fix (k l addr : Nat) :
      (a.world p body h out i m).e.elems (.sp .param) k l addr =
      ((scalarLaunch ⟨0,1,by decide⟩ (fun _ => none) []).env (a.kernel []) 0 0).elems
        (.sp .param) k l addr := by unfold Env.elems; rfl
  have slice (off k v : Nat) (eq : Dense.pack (p.words a.task) / 2^(8*off) % 2^(8*k) = v) :
      Param (a.world p body h out i m) k v (a.at0 off k) :=
    word fr _ (init0 (a := a) (p := p)) eq
  obtain ⟨h0,h1,h2,h3⟩ := fit
  unfold B at h0 h1 h2 h3
  refine ⟨⟨a.at1,?_,word fr _ (init1 (a := a)) ?_⟩,
    ⟨a.at0 0 8,?_,slice _ _ _ ?_⟩,⟨a.at0 8 8,?_,slice _ _ _ ?_⟩,
    ⟨a.at0 16 8,?_,slice _ _ _ ?_⟩,⟨a.at0 24 8,?_,slice _ _ _ ?_⟩,?_⟩
  · rw [fix]; rcases a with ⟨t,w⟩; cases t <;> cases w <;> decide +kernel
  · have := a.size.2; omega
  · rw [fix]; rcases a with ⟨t,w⟩; cases t <;> cases w <;> decide +kernel
  · simp only [Dense.pack,Args.words,List.cons_append,List.nil_append,List.foldr_cons,B]; omega
  · rw [fix]; rcases a with ⟨t,w⟩; cases t <;> cases w <;> decide +kernel
  · simp only [Dense.pack,Args.words,List.cons_append,List.nil_append,List.foldr_cons,B]; omega
  · rw [fix]; rcases a with ⟨t,w⟩; cases t <;> cases w <;> decide +kernel
  · simp only [Dense.pack,Args.words,List.cons_append,List.nil_append,List.foldr_cons,B]; omega
  · rw [fix]; rcases a with ⟨t,w⟩; cases t <;> cases w <;> decide +kernel
  · simp only [Dense.pack,Args.words,List.cons_append,List.nil_append,List.foldr_cons,B]; omega
  · intro he
    refine ⟨?_,slice _ _ _ ?_,slice _ _ _ ?_,?_,slice _ _ _ ?_,slice _ _ _ ?_,
      slice _ _ _ ?_,slice _ _ _ ?_⟩
    all_goals first
      | rw [fix]; rcases a with ⟨t,w⟩; cases t <;> cases w <;> first | contradiction | decide +kernel
      | have hx := Bool.toNat_le p.x
        have hy := Bool.toNat_le p.y
        have hz := Bool.toNat_le p.msg
        simp only [Dense.pack,Args.words,he,ite_true,List.cons_append,List.nil_append,
          List.foldr_cons,List.foldr_nil,B]
        omega

theorem launch (inside : i < (a.n+31)/32*32) :
    let e := (a.world p body h out i m).e
    e.initial 0 = some 32 ∧ e.initial 1 = some (i/32) ∧ e.initial 2 = some (i%32) := by
  have hc : i/32 < (a.n+31)/32 := by omega
  simp [Mode.world,Mode.batch,Batch.env,Batch.launch,Mode.kernel,KLaunch.env,threadEnv,sregOf,
    coord,pos,Nat.mod_eq_of_lt hc]

end ExpLUT.InitPTX
