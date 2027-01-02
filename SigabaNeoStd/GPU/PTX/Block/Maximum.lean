import SigabaNeoStd.GPU.PTX.Block.Access

/-!
# Unsigned atomic maxima on a single global word

At either width, the value returned by the atom is the actual old value.
There is no assumption that a particular lane is the first to update it.
-/

namespace PtxSym.Block.Maximum
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Word where
  n : ℕ
  width : n = 4 ∨ n = 8
  locs : List Loc
  size : locs.length = n
  unique : locs.Nodup

variable {w : Word} {m m' : Mem} {a b v i : ℕ} {l : Loc} {r : StepOut Loc}
  {e : Env Reg Loc} {s : Thread} {dest : Reg} {ptr src : Src Reg}

def Word.owns (w : Word) (l : Loc) := l ∈ w.locs

def Word.Has (w : Word) (m : Mem) (a : ℕ) :=
  a < 2^(8*w.n) ∧ ∀ j l, w.locs[j]? = some l → m l = .num (bits a (8*j) 8)

theorem Word.Has.only (ha : w.Has m a) (hb : w.Has m b) : a = b := by
  apply eq_of_bits_eight ha.1 hb.1
  intro j hj
  have ej := List.getElem?_eq_getElem (by rw [w.size]; exact hj : j < w.locs.length)
  exact Val.num.inj ((ha.2 _ _ ej).symm.trans (hb.2 _ _ ej))

theorem Word.Has.same (ha : w.Has m a) (he : ∀ l, w.owns l → m l = m' l) :
    w.Has m' a :=
  ⟨ha.1,fun j l hl => (he _ (List.mem_of_getElem? hl)).symm.trans (ha.2 j l hl)⟩

theorem Word.updated (w : Word) (m : Mem) (ha : a < 2^(8*w.n)) :
    w.Has (upd m w.locs a) a := by
  refine ⟨ha,fun j l hl => ?_⟩
  rw [upd,ite_eq_left (List.mem_of_getElem? hl)]
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp hl
  rw [w.unique.idxOf_getElem j hj]

def Word.instr (w : Word) (dest : Reg) (ptr src : Src Reg) (sp : Win := .sp .global) : Instr Reg :=
  .atom (.strong (.relaxed,.relaxed) .gpu) sp w.n
    (.alu (.max (8*w.n) false)) dest ptr [src]

def Word.event (w : Word) (v : ℕ) (old : Val) : StepOut Loc :=
  ⟨[[.acc ⟨w.locs, .rmw (.strong (.relaxed,.relaxed) .gpu)
    (.atom (.alu (.max (8*w.n) false) v) w.n) (some .ret) old⟩]],[]⟩

theorem Word.transfer (ha : w.Has m a) (hv : v < 2^(8*w.n)) :
    Transfer m (w.event v (.num a)) (upd m w.locs (max a v)) :=
  .memory (.maxU w.width w.size w.unique ha.1 hv ha.2)

theorem Word.unique_transfer (ha : w.Has m a) {old : Val}
    (ht : Transfer m (w.event v old) m') :
    old = .num a ∧ m' = upd m w.locs (max a v) := by
  cases ht with
  | memory access =>
    change Access m [.acc ⟨w.locs, .rmw (.strong (.relaxed,.relaxed) .gpu)
      (.atom (.alu (.max (8*w.n) false) v) w.n) (some .ret) old⟩] m' at access
    generalize ek : 8*w.n = k at access
    cases access with
    | maxU _ _ _ bound _ read =>
      rw [Word.Has.only ⟨bound,read⟩ ha]
      exact ⟨rfl,rfl⟩

/-- The byte update in the interleaving semantics is exactly Lachesis's
unsigned maximum at the width of the decoded instruction. -/
theorem Word.update_eq (w : Word) (ha : a < 2^(8*w.n)) (hv : v < 2^(8*w.n)) :
    Upd.eval (.atom (.alu (.max (8*w.n) false) v) w.n) (.num a) =
      some (.num (max a v)) := by
  simp only [Upd.eval,AtomUpd.apply,AluOp.apply,Cmp.on,Cmp.test,
    Bool.false_eq_true,↓reduceIte,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hv,
    decide_eq_true_eq,Nat.cast_lt]
  split
  · rename_i h
    rw [max_eq_right h.le,Nat.mod_eq_of_lt hv]
  · rename_i h
    rw [max_eq_left (le_of_not_gt h),Nat.mod_eq_of_lt ha]

variable {sp : Win}

private theorem instruction (hf : s.fault = false) (hp : s.val e ptr = some i)
    (hs : s.val e src = some v) (hv : v < 2^(8*w.n))
    (addr : e.bytes sp w.n w.n i = some w.locs)
    (dest : Reg) (x : Val) (a : ℕ) :
    step e s none (w.instr dest ptr src sp) (x,a) =
      if Loaded w.n x a then some (w.event v x,(s.set dest a).adv) else none := by
  unfold Word.instr step Instr.step
  by_cases ld : Loaded w.n x a <;>
    simp [hf,Guard.eval,hp,hs,addr,AtomUpd.of,Word.event,ld,Nat.mod_eq_of_lt hv]

theorem Word.execute (hf : s.fault = false)
    (hc : e.code[s.pc]? = some (none,w.instr dest ptr src sp))
    (hp : s.val e ptr = some i) (hs : s.val e src = some v)
    (hv : v < 2^(8*w.n)) (addr : e.bytes sp w.n w.n i = some w.locs)
    (ha : w.Has m a) :
    Valid e s (w.event v (.num a)) (s.set dest a).adv ∧
    ∀ r z m', Valid e s r z → Transfer m r m' →
      r = w.event v (.num a) ∧ z = (s.set dest a).adv ∧
      m' = upd m w.locs (max a v) := by
  unfold Valid
  rw [hc]
  constructor
  · refine ⟨(.num a,a),?_⟩
    rw [instruction hf hp hs hv addr,ite_eq_left
      (show Loaded w.n (.num a) a from (Nat.mod_eq_of_lt ha.1).symm)]
  · rintro r z m' ⟨⟨x,b⟩,ok⟩ tr
    rw [instruction hf hp hs hv addr] at ok
    split at ok
    · rename_i ld
      cases ok
      obtain ⟨rfl,eq⟩ := Word.unique_transfer ha tr
      have ev : b = a := ld.trans (Nat.mod_eq_of_lt ha.1)
      rw [ev]
      exact ⟨rfl,rfl,eq⟩
    · contradiction

end PtxSym.Block.Maximum
