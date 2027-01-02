import SigabaNeoStd.GPU.PTX.Coop.Counter

namespace PtxSym.Block.Coop
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192


/-! The cooperative barrier uses acq_rel atom.add on the four ABI
status bytes. The record and the destination register come from the
Lachesis instruction step, including the old value returned by the RMW. -/
variable {ptrReg : Reg}
variable {n : ℕ} [NeZero n] {h live : Bool} {c d : Fin n} {v : ℕ}

variable {e : Env Reg Loc} {s z : Thread} {src dst : Reg} {m m' : Mem}
  {val : Val} {r : StepOut Loc} {addr : ℕ}

def locations := (List.range 4).map (Loc.heap 5)
def counterAddr (ptrReg : Reg) : Src Reg := .disp ptrReg 64 0

theorem stat_iff (l : Loc) : stat l ↔ l ∈ locations := by
  simp [stat,bytes,locations,eq_comm]

theorem Has.read (h : Has m v) (j : ℕ) (l : Loc) (hl : locations[j]? = some l) :
    m l = .num (bits v (8*j) 8) := by
  have hj := (List.getElem?_eq_some_iff.mp hl).1
  simp only [locations,List.length_map,List.length_range] at hj
  simp only [locations,List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.some.injEq] at hl
  exact hl ▸ h j hj

theorem Has.identify (h : Has m v) (hv : v < 2^32) {u : ℕ} (hu : u < 2^32)
    (read : ∀ j l, locations[j]? = some l → m l = .num (bits u (8*j) 8)) : u = v := by
  refine eq_of_bits_eight (n := 4) hu hv ?_
  intro j hj
  have he : locations[j]? = some (.heap 5 j) := by simp [locations,List.getElem?_range hj]
  exact Val.num.inj ((read _ _ he).symm.trans (h _ hj))

theorem updated (m : Mem) (v : ℕ) : Has (upd m locations v) v := by
  intro j hj
  have he : locations[j]? = some (.heap 5 j) := by simp [locations,List.getElem?_range hj]
  have hm := List.mem_of_getElem? he
  rw [upd,ite_eq_left hm]
  interval_cases j <;> rfl

theorem updated_outside (m : Mem) (v : ℕ) (l : Loc) (hl : ¬stat l) :
    m l = upd m locations v l := (ite_eq_right (mt (stat_iff l).mpr hl)).symm

def addInstr (ptrReg dst src : Reg) : Instr Reg :=
  .atom (.strong (.acquire,.release) .gpu) .generic 4 (.alu (.add 32)) dst (counterAddr ptrReg) [.reg src]

def addEvent (c : Fin n) (u : Val) : StepOut Loc :=
  ⟨[[.acc ⟨locations, .rmw (.strong (.acquire,.release) .gpu)
    (.atom (.alu (.add 32) (delta c)) 4) (some .ret) u⟩]],[]⟩

theorem add_fits (c : Fin n) (v : Val) :
    fits (fun _ => True) stat (addEvent c v) := by
  simp [fits,addEvent,within,stat_iff]

theorem add_transfer (h : Has m v) (hv : v < 2^32) (c : Fin n) :
    Transfer m (addEvent c (.num v)) (upd m locations ((v + delta c) % 2^32)) :=
  .memory (.add32 rfl (by decide) hv h.read)

theorem add_unique (h : Has m v) (hv : v < 2^32) (r : Transfer m (addEvent c val) m') :
    val = .num v ∧ m' = upd m locations ((v + delta c) % 2^32) := by
  cases r with
  | memory a =>
    cases a with
    | add32 _ _ bound read => rw [h.identify hv bound read]; exact ⟨rfl,rfl⟩

theorem add_step (hf : s.fault = false) (ha : s.val e (counterAddr ptrReg) = some addr)
    (hs : s.regs src = some (delta c)) (ptr : e.bytes .generic 4 4 addr = some locations)
    (dst : Reg) (x : Val) (a : ℕ) :
    step e s none (addInstr ptrReg dst src) (x,a) =
      if Loaded 4 x a then some (addEvent c x,(s.set dst a).adv) else none := by
  unfold addInstr step Instr.step
  by_cases l : Loaded 4 x a <;>
    simp [hf,Guard.eval,ha,hs,ptr,AtomUpd.of,addEvent,l]
  exact delta_bound c

theorem add_ok (hf : s.fault = false) (hc : e.code[s.pc]? = some (none,addInstr ptrReg dst src))
    (ha : s.val e (counterAddr ptrReg) = some addr) (hs : s.regs src = some (delta c))
    (ptr : e.bytes .generic 4 4 addr = some locations) (hv : v < 2^32) (h : Has m v) :
    Valid e s (addEvent c (.num v)) (s.set dst v).adv ∧
    ∀ r z m', Valid e s r z → Transfer m r m' →
      r = addEvent c (.num v) ∧ z = (s.set dst v).adv ∧
      m' = upd m locations ((v + delta c) % 2^32) := by
  unfold Valid
  rw [hc]
  constructor
  · refine ⟨(.num v,v),?_⟩
    rw [add_step hf ha hs ptr,ite_eq_left (show Loaded 4 (.num v) v from (Nat.mod_eq_of_lt hv).symm)]
  · rintro r z m' ⟨⟨x,a⟩,ok⟩ tr
    rw [add_step hf ha hs ptr] at ok
    split at ok
    · rename_i ld
      cases ok
      obtain ⟨rfl,eq⟩ := add_unique h hv tr
      have ev : a = v := ld.trans (Nat.mod_eq_of_lt hv)
      rw [ev]
      exact ⟨rfl,rfl,eq⟩
    · contradiction

end PtxSym.Block.Coop
