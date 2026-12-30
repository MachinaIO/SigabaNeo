import SigabaNeoStd.GPU.PTX.Block.Barrier
import SigabaNeoStd.GPU.PTX.Coop.Site
import SigabaNeoStd.GPU.PTX.Coop.Run

namespace PtxSym.Block.Coop
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192


/-! A cooperative synchronization starts and ends at block barriers.
The leader executes the atomic protocol. Other lanes go directly to
the second barrier, possibly before the leader has reached the first
atomic instruction. -/
variable {ptrReg : Reg}
variable {n : ℕ} [NeZero n] {P : Machine (Threads n)} {x y z : State (Threads n)}
  {c : Fin n} {s : Thread} {h old : Bool} {k v : ℕ} {e : Event (Threads n)}

export PtxSym.Block (Regs)

def Barrier (code : List PInstr) (i : ℕ) :=
  code[i]? = some (none,.bar (.imm 0) (.imm 0) .sync)

def stopAt (pc : ℕ) (ρ : Regs n) : Condition n := fun t s => Abs s pc (ρ t)

structure Link (P : Machine (Threads n)) (h : Bool) (i j : ℕ) (pre post : Regs n) where
  gate : Gate P h
  ready : ∀ t s, Abs s i (pre t) → reached (P.env t) s .cta
  start : ∀ t s, Abs s (i+1) (pre t) → MoveTo P t (gate.before t) s
  finish : ∀ t s, gate.rest t s → Abs s j (post t)

variable {t : Threads n} {i j d pc : ℕ} {pre post ρ : Regs n} {C : List PInstr}

def target (pc d : ℕ) (ρ : Regs n) (t : Threads n) (s : Thread) :=
  if t.2 = 0 then Abs s pc (Site.arrive d t.1 (ρ t)) else Abs s (pc+7) (ρ t)

def Link.ofSite (site : Site C pc d ptrReg) (h : Bool) (code : ∀ t, (P.env t).code = C)
    (left : Barrier C i) (right : Barrier C j)
    (hb : ∀ c, below (d-1) (ρ (c,0)) = true) (a : UInt64)
    (ha : ∀ c, look (ρ (c,0)) ptrReg = some a)
    (bytes : ∀ c, (P.env (c,0)).bytes .generic 4 4 a.toNat = some locations)
    (send : ∀ t s, Abs s (i+1) (pre t) → MoveTo P t (target pc d ρ t) s)
    (tail : ∀ t s, Abs s (pc+7) (ρ t) → MoveTo P t (stopAt j post t) s) :
    Link P h i j pre post := by
  have done : ∀ t s, stopAt j post t s → s.fault = false ∧ reached (P.env t) s .cta :=
    fun t s hs => ⟨hs.1,by rw [reached,code,hs.2.1];exact right⟩
  let g := site.gate h ρ (stopAt j post) code hb a ha bytes tail done
  refine ⟨g,fun t s hs => by rw [reached,code,hs.2.1];exact left,?_,fun _ _ hs => hs⟩
  rintro ⟨c,r⟩ s hs m
  obtain ⟨u,lane,hu⟩ := send (c,r) _ hs m
  by_cases he : r = 0
  · subst r
    rw [target,ite_eq_left (by rfl)] at hu
    exact ⟨u,lane,hu⟩
  · rw [target,ite_eq_right he] at hu
    obtain ⟨z,more,hz⟩ := tail (c,r) _ hu m
    exact ⟨z,lane.before more,by rw [Gate.before,ite_eq_right he];exact hz⟩

theorem Link.enter (link : Link P h i j pre post) {R W : Loc → Prop}
    (g : Geometry P) (run : Spec P (blockOf c) 2 R W x y)
    (ready : ∀ t, blockOf c t → Abs (y.thread t) i (pre t)) :
    Spec P (blockOf c) 2 R W x (Block.advance y) ∧
      ∃ k, Queue P c link.gate.before k (Block.advance y) := by
  refine ⟨run.blockSync g (fun t ht => ⟨(ready t ht).1,link.ready _ _ (ready t ht)⟩),?_⟩
  apply Queue.start
  intro t ht
  have a := ready t ht
  exact link.start t ((Block.advance y).thread t) ⟨a.1,congrArg (·+1) a.2.1,a.2.2⟩ _

theorem Link.leave (link : Link P h i j pre post)
    (ready : ∀ t, blockOf c t → link.gate.rest t (x.thread t)) :
    ∀ t, blockOf c t → Abs ((Block.advance x).thread t) (j+1) (post t) := by
  intro t ht
  have a := link.finish _ _ (ready t ht)
  exact ⟨a.1,congrArg (·+1) a.2.1,a.2.2⟩

def follower (t : Threads n) : UInt64 := if t.2 = 0 then 0 else 1

omit [NeZero n] in
theorem follower_eq (t : Threads n) :
    (if (u t.2).toNat % 2^32 = (0:UInt64).toNat % 2^32 then (0:UInt64) else 1) =
      follower t := by
  rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega : t.2.val < 2^32)]
  simp only [follower,UInt64.toNat_zero,Nat.zero_mod,Fin.val_eq_zero_iff]

theorem increment (max : n < 2^31) (c : Fin n) :
    (if (if (u c).toNat % 2^32 = (0:UInt64).toNat % 2^32 then (1:UInt64) else 0) = 0
      then (1:UInt64) else low32 (2147483649-u n)) = u (delta c) := by
  rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega : c.val < 2^32)]
  by_cases he : c = 0
  · subst c
    simp only [Fin.val_zero,UInt64.toNat_zero,Nat.zero_mod,↓reduceIte,delta]
    rw [ite_eq_right (by decide : (1:UInt64) ≠ 0)]
    apply UInt64.toNat_inj.mp
    rw [low32_toNat,UInt64.toNat_sub,toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega)]
    norm_num
    omega
  · have ne : c.val ≠ 0 := fun h => he (Fin.ext h)
    simp [ne,delta,he,u]

theorem elect {pred : ℕ} {regs : SymRegs} (hs : Abs s i regs)
    (hc : (P.env t).code = C) (sel : C[i]? = some (some (pred,true),.bra (pc+7)))
    (flag : look regs pred = some (follower t))
    (preserve : Live regs (ρ t))
    (leader : ∀ s, Abs s (i+1) regs →
      MoveTo P t (fun v => Abs v pc (Site.arrive d t.1 (ρ t))) s) :
    MoveTo P t (target pc d ρ t) s := by
  intro m
  unfold follower at flag
  by_cases he : t.2 = 0
  · rw [ite_eq_left he] at flag
    obtain ⟨a,first,ha⟩ := fall (R := blank) (M := m) (N := m) hs hc sel flag
    obtain ⟨z,more,hz⟩ := leader _ ha m
    exact ⟨z,first.before more,by rw [target,ite_eq_left he];exact hz⟩
  · rw [ite_eq_right he] at flag
    obtain ⟨z,jump,hz⟩ := taken (R := blank) (M := m) (N := m) hs hc sel flag (by decide)
    exact ⟨z,jump,by rw [target,ite_eq_right he];exact hz.sub preserve.sub⟩

omit [NeZero n] in
theorem already {Q : Thread → Prop} (a : Q s) : MoveTo P t Q s := fun _ => ⟨_,.nil _,a⟩

end PtxSym.Block.Coop
