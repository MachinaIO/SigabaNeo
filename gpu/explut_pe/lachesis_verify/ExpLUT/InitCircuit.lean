import ExpLUT.InitSeed

/-! Pure word semantics of the residual program. Its inputs have no
locations, private data, PTX frames, fuel counters or replay state.
Writes remain in reverse time order for the byte-level publication law. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify

structure Data where
  r : RF
  temp : Nat → Nat
  words : Words
  log : List (Bank × Nat × Nat)

def Data.reg (x : Data) (i : Nat) := (x.r i).getD 0
def Data.putReg (x : Data) (i v : Nat) := { x with r := put x.r i v }
def Data.read (x : Data) (d : Nat) (b : Bank) (u : Nat) := x.putReg d (x.words b u)

def Data.save (x : Data) (v w : Nat) :=
  { x with temp := fun j => if j = v then w else x.temp j }

def Data.write (x : Data) (b : Bank) (u w : Nat) :=
  { x with words := changeWord x.words b u w, log := (b,u,w)::x.log }

def pack32 (a b : Nat) := a%2^32 + 2^32*(b%2^32)
def inputs (r : RF) (xs : List (Src Reg)) := xs.map fun a => (arg r a).getD 0

theorem inputs_ok {r : RF} {xs : List (Src Reg)} {vs : List Nat}
    (h : xs.mapM (arg r) = some vs) : inputs r xs = vs := by
  induction xs generalizing vs with
  | nil => simpa [inputs] using h
  | cons a xs ih =>
    cases ha : arg r a with
    | none => simp [ha] at h
    | some v =>
      cases hv : xs.mapM (arg r) with
      | none => simp [ha,hv] at h
      | some ys =>
        simp [ha,hv] at h
        change (arg r a).getD 0 :: inputs r xs = vs
        rw [← h,ih hv,ha];rfl

def Data.exec (x : Data) (p : Args) : Act → Data
  | .nop => x
  | .param d b => x.putReg d (b.base p)
  | .alu op d xs => x.putReg d (op.apply (inputs x.r xs))
  | .read d b u => x.read d b u
  | .write d b u => x.write b u (x.reg d % B)
  | .narrow d b u none => x.putReg d (x.words b u % 2^32)
  | .narrow d b u (some e) => (x.putReg d (x.words b u % 2^32)).putReg e (x.words b u / 2^32)
  | .load d v => x.putReg d (x.temp v)
  | .save d v none => x.save v (x.reg d%B)
  | .save d v (some e) => x.save v (pack32 (x.reg d) (x.reg e))
  | .dual d e v => (x.save v (x.reg d%B)).save (v+8) (x.reg e%B)
  | .skip flag d b u sub =>
    if x.reg flag = 0 then
      let y := x.read d b u
      match sub with
      | none => y
      | some e => y.putReg e ((AluOp.sub 64).apply [x.words b u,x.reg e])
    else x

def render (p : Args) (m : ByteMemory) : List (Bank × Nat × Nat) → ByteMemory
  | [] => m
  | (b,u,w)::xs => storeAt (render p m xs) (b.base p + u) 8 w

def Live (l : Lane) (m : Bytes) (v w : Nat) :=
  w < B ∧ ∀ j < 8, m[l.byte (v+j)]? = some (byteOf w j)

def Scratch (l : Lane) (m : Bytes) (s : State) (x : Data) :=
  ∀ v, v%8 = 0 → s.live[v/8]? = some true → Live l m v (x.temp v)

structure Link (l : Lane) (c : Context) (m₀ : Bytes) (s : State) (x : Data)
    (m : Bytes) (f : Replay.Frame) : Prop where
  region : Region l c
  fresh : Fresh m
  valued : Valued c l.p x.words
  resident : Resident l c m x.words
  scratch : Scratch l m s x
  pc : f.pc = s.pc
  regs_eq : regs (l.w m) f = x.r
  types : Regs l.p s.r x.r
  stored_eq : stored l.h m = render l.p (stored l.h m₀) x.log
  snapshot_eq : snapshot l.h m = render l.p (snapshot l.h m₀) x.log
  owns : ∀ b u v, (b,u,v) ∈ x.log → c.valid b u ∧ c.owned b u ∧ v < B

variable {l : Lane} {c : Context} {m m₀ : Bytes} {s : State} {x : Data} {f : Replay.Frame}

def Progress (l : Lane) (c : Context) (m₀ : Bytes) (x : Data) (m : Bytes)
    (f : Replay.Frame) (z : Step) :=
  ∃ g u k, k ≤ z.cost ∧ Link l c m₀ z.next (x.exec l.p z.act) u g ∧
    ∀ n, run (l.w m) (n+k) f = run (l.w u) n g

theorem Link.evolve (h : Link l c m₀ s x m f) {z : Step} {g : Replay.Frame}
    (pc : g.pc = z.next.pc) (r : regs (l.w m) g = (x.exec l.p z.act).r)
    (t : Regs l.p z.next.r (x.exec l.p z.act).r)
    (live : z.next.live = s.live) (tmp : (x.exec l.p z.act).temp = x.temp)
    (words : (x.exec l.p z.act).words = x.words) (log : (x.exec l.p z.act).log = x.log) :
    Link l c m₀ z.next (x.exec l.p z.act) m g := by
  refine ⟨h.region,h.fresh,words.symm ▸ h.valued,words.symm ▸ h.resident,?_,pc,r,t,?_,?_,?_⟩
  · intro v al hv
    rw [tmp]
    rw [live] at hv
    exact h.scratch v al hv
  · rw [log,h.stored_eq]
  · rw [log,h.snapshot_eq]
  · rw [log]; exact h.owns

theorem Link.cycle (h : Link l c m₀ s x m f) {d v : Nat} {t : Tag} {a : Act} {ins}
    (cycle : Cycle (l.w m) x.r ins (put x.r d v)) (fetch : l.body[s.pc]? = some ins)
    (hold : Holds l.p t v) (exec : x.exec l.p a = x.putReg d v) :
    Progress l c m₀ x m f (s.dst d t a) := by
  obtain ⟨g,rg,pg,k⟩ := cycle f h.regs_eq (by rw [h.pc];exact fetch)
  refine ⟨g,m,1,le_rfl,?_,k⟩
  unfold State.dst
  simp only [exec]
  exact ⟨h.region,h.fresh,h.valued,h.resident,h.scratch,pg.trans (by rw [h.pc]),rg,
    set h.types hold,h.stored_eq,h.snapshot_eq,h.owns⟩

theorem Link.arith (h : Link l c m₀ s x m f) {z : Step} {op d xs}
    (fetch : l.body[s.pc]? = some (none,.alu op d xs))
    (ok : aluStep s op d xs = some z) : Progress l c m₀ x m f z := by
  unfold aluStep at ok
  split at ok
  next ts args =>
    split at ok
    next good =>
      cases ok
      obtain ⟨vs,hv,rel⟩ := sources h.types xs args
      exact h.cycle (alu vs _ hv good.1 (safe_ok good.2 rel) rfl) fetch
        (special_ok rel) (by simp [Data.exec,inputs_ok hv])
    contradiction
  contradiction

theorem Link.place (h : Link l c m₀ s x m f) {p : Nat} {off : Int} {u : Nat} {b : Bank}
    (ok : addr c s p off = some (b,u)) :
    c.valid b u ∧ 0 ≤ off ∧ ∃ w, x.r p = some w ∧ w+off.toNat = b.base l.p+u := by
  unfold addr at ok
  split at ok
  next d k tag =>
    dsimp only at ok
    split at ok
    next good =>
      cases ok
      refine ⟨good.2,good.1,?_⟩
      obtain ⟨w,hw,hv⟩ := h.types _ _ tag
      have limit := (h.region.span _ _ good.2).2
      refine ⟨w,hw,?_⟩
      rw [show w = _ from hv,Nat.mod_eq_of_lt (by omega)]
      omega
    contradiction
  contradiction

theorem Link.offset (h : Link l c m₀ s x m f) {p : Nat} {off : Int} {v : Nat}
    (ok : slot c s p off = some v) :
    v%8 = 0 ∧ v+8 ≤ l.a.bytes ∧ 0 ≤ off ∧ ∃ w, x.r p = some w ∧ w+off.toNat = 786432+v := by
  unfold slot at ok
  split at ok
  next w tag =>
    dsimp only at ok
    split at ok
    next good =>
      rw [← Option.some.inj ok]
      obtain ⟨y,hy,hv⟩ := h.types _ _ tag
      rw [← h.region.mode]
      exact ⟨good.2.2.1,good.2.2.2,good.1,y,hy,by rw [show y = w from hv,good.2.1]⟩
    contradiction
  contradiction

end Verify
end ExpLUT.InitPTX
