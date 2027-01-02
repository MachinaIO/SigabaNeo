import SigabaNeoStd.GPU.PTX.Decode.Normalize

/-! Search and statement checkpoints for large decoder frames. -/
namespace PtxSym.Normalize
open Lachesis Lachesis.Front

/-- Each leaf retains the original ordered declarations. Only a verified
numeric separation can skip either side of a branch. -/
inductive Index where
  | leaf (fr : Frame)
  | fork (cut : Option ℕ) (left right : Index)

namespace Index

def frame : Index → Frame
  | .leaf fr => fr
  | .fork _ l r => l.frame ++ r.frame

def check (lo hi : ℕ) : Index → Bool
  | .leaf fr => fr.all fun p => let k := fingerprint p.1; lo ≤ k && k ≤ hi
  | .fork none l r => l.check lo hi && r.check lo hi
  | .fork (some k) l r =>
      lo ≤ k && k < hi && l.check lo k && r.check (k+1) hi

def get (s : String) : Index → Option Bind
  | .leaf fr => fr.lookup s
  | .fork none l r => (l.get s).orElse fun _ => r.get s
  | .fork (some k) l r => if fingerprint s ≤ k then l.get s else r.get s

private theorem outside (fr : Frame) (s : String) (h : ∀ p ∈ fr, fingerprint s ≠ fingerprint p.1) :
    fr.lookup s = none := by
  refine List.lookup_eq_none_iff.mpr fun p hp => ?_
  exact bne_iff_ne.mpr fun he => h p hp (congrArg fingerprint he)

theorem valid {t : Index} {lo hi : ℕ} (h : t.check lo hi = true) (s : String) :
    (∀ p ∈ t.frame, lo ≤ fingerprint p.1 ∧ fingerprint p.1 ≤ hi) ∧
    t.get s = t.frame.lookup s := by
  induction t generalizing lo hi with
  | leaf fr =>
    refine ⟨?_, rfl⟩
    simpa only [frame, check, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h
  | fork cut l r il ir =>
    cases cut with
    | none =>
      obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨al, bl⟩ := il hl
      obtain ⟨ar, br⟩ := ir hr
      constructor
      · intro p hp
        exact (List.mem_append.mp hp).elim (al p) (ar p)
      · rw [get, bl, br, frame, List.lookup_append]
        cases l.frame.lookup s <;> rfl
    | some k =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨a,b⟩,hl⟩,hr⟩ := h
      obtain ⟨al, bl⟩ := il hl
      obtain ⟨ar, br⟩ := ir hr
      constructor
      · intro p hp
        rcases List.mem_append.mp hp with h | h
        · specialize al p h; omega
        · specialize ar p h; omega
      · rw [get, bl, br, frame, List.lookup_append]
        split
        · have e := outside r.frame s fun p hp => by specialize ar p hp; omega
          rw [e]; cases l.frame.lookup s <;> rfl
        · have e := outside l.frame s fun p hp => by specialize al p hp; omega
          rw [e]; rfl

def named (t : Index) (s : String) : Option Bind :=
  (t.get s).orElse fun _ => (key s).bind (t.get ·)

theorem named_eq {t : Index} (h : t.check 0 (2^1024) = true) :
    Frame.named t.frame = t.named := by
  funext s
  simp only [named, Frame.named, key_eq, (valid h _).2]

end Index

def resolve (trees : List Index) (s : String) : Option Bind :=
  trees.findSome? fun t => t.named s

def Indexed (frames : List Frame) (trees : List Index) : Prop :=
  ∀ s, frames.findSome? (Frame.named · s) = resolve trees s

theorem indexed {frames : List Frame} {trees : List Index} (h : trees.map Index.frame = frames)
    (hc : trees.all (Index.check 0 (2^1024)) = true) : Indexed frames trees := by
  subst frames
  intro s
  induction trees with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hc
    specialize ih h2
    simp only [List.map_cons, List.findSome?_cons, Index.named_eq h1, resolve] at *
    rw [ih]

/-- The declarations and the prior code prefix are constant across
a statement checkpoint. Only the emitted suffix needs re-evaluating. -/
structure Chunk where
  lits : Array ℕ := #[]
  code : Array (Stm × Option (List ℕ)) := #[]
  labels : List (String × ℕ × ℕ) := []

def extend (pre : ReadBodyAcc) (c : Chunk) : ReadBodyAcc :=
  let (frames, blocks, nb, nx, vns, lits, code, labels, tables, keys, kts) := pre
  (frames, blocks, nb, nx, vns, lits ++ c.lits, code ++ c.code, labels ++ c.labels, tables, keys, kts)

def readChunk (used : List PTX.SReg) (trees : List Index) (base : ℕ) :
    List BItem → Chunk → DM (Option Chunk)
  | [], c => pure (some c)
  | .stmt st :: todo, c => do
    let (g, o, r) ← decodeStmt { name := resolve trees, sreg := gridSlot used } st
    readChunk used trees base todo
      { c with lits := c.lits ++ r.lits, code := c.code.push ((g, o), some [0]) }
  | .label l :: todo, c =>
    readChunk used trees base todo { c with labels := c.labels ++ [(l, 0, base + c.code.size)] }
  | _ :: _, _ => pure none

def count (pre : ReadBodyAcc) : ℕ := pre.2.2.2.2.2.2.1.size
theorem count_extend (pre : ReadBodyAcc) (c : Chunk) : count (extend pre c) = count pre + c.code.size := by
  simp [count, extend]

private theorem readChunk_sound {pre : ReadBodyAcc} {trees : List Index} {base : ℕ}
    {used : List PTX.SReg} (V : Vars) (hn : Indexed pre.1 trees) (hb : pre.2.1 = [0])
    (hpc : count pre = base) (is : List BItem) {s s' : DState} {c c' : Chunk}
    (h : (readChunk used trees base is c).run s = .ok (some c', s')) :
    (runChunkDM (readBodySimpleStep used V) is (extend pre c)).run s = .ok (some (extend pre c'), s') := by
  induction is generalizing s c with
  | nil =>
    simp only [readChunk, StateT.run_pure] at h
    injection h with h
    injection h with h1 h2
    injection h1 with h3
    subst c'; subst s'
    rfl
  | cons a is ih =>
    cases a with
    | label l =>
      rw [readChunk] at h
      rw [runChunkDM]
      simp only [readBodySimpleStep, extend, List.append_assoc, Array.size_append]
      unfold count at hpc
      rw [hpc]
      have done := ih h
      simp only [extend, hb] at done ⊢
      exact done
    | stmt st =>
      have hE : (fun s => pre.1.findSome? (Frame.named · s)) = resolve trees := funext hn
      rw [readChunk] at h
      rw [runChunkDM]
      simp only [readBodySimpleStep, extend, read_eq, hE, hb, StateT.run_bind, StateT.run_pure] at h ⊢
      simp only [Bind.bind, Except.bind] at h ⊢
      cases he : (decodeStmt { name := resolve trees, sreg := gridSlot used } st).run s with
      | error e => rw [he] at h; cases h
      | ok p =>
        obtain ⟨⟨g,o,r⟩,s1⟩ := p
        rw [he] at h
        simp only [Array.append_assoc, Array.push_append]
        have done := ih h
        simp only [extend, hb] at done
        exact done
    | _ => simp only [readChunk, StateT.run_pure] at h; cases h

theorem checkChunk {pre : ReadBodyAcc} {trees : List Index} {base : ℕ}
    {used : List PTX.SReg} {V : Vars} (hn : Indexed pre.1 trees) (hb : pre.2.1 = [0])
    (hpc : count pre = base) (is : List BItem) {s s' : DState} {c : Chunk}
    (h : (readChunk used trees base is {}).run s = .ok (some c, s')) :
    (runChunkDM (readBodySimpleStep used V) is pre).run s = .ok (some (extend pre c), s') := by
  have h0 : extend pre {} = pre := by simp [extend]
  simpa only [h0] using readChunk_sound V hn hb hpc is h

end PtxSym.Normalize
