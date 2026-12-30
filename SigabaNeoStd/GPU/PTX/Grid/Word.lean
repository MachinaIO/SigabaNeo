import SigabaNeoStd.GPU.PTX.Grid.Readback
import SigabaNeoStd.GPU.PTX.Launch

namespace PtxSym.Grid
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T E : Type} {P : Prog T Nat Nat Loc Reg} {n : ℕ}

/-- Only lane zero stores the ABI success status. -/
def statusAt (i : ℕ) (l : Loc) : Prop := i = 0 ∧ ∃ j < 4, l = .heap 5 j

def dataAt (i : ℕ) (l : Loc) : Prop := ∃ j < 8, l = .heap 6 (8*i+j)

def writable (N : ℕ) (l : Loc) : Prop :=
  (∃ k < 8*N, l = .heap 6 k) ∨ ∃ k < 4, l = .heap 5 k

abbrev statusByte (k : Fin 4) := (((0 : UInt32) >>> UInt32.ofNat (8*k.val)) &&& 0xFF).toUInt8

abbrev wordByte (w : UInt64) (j : ℕ) :=
  ((w >>> UInt64.ofNat (8*j)) &&& 0xFF).toUInt8

/-- A prefix reaching the body after the optional store to status. -/
def Prologue (Q : Prog Unit Nat Nat Loc Reg) (WL : Loc → Prop) (s z : TState Reg)
    (i : ℕ) : Prop :=
  ∃ p : PtxSeg Q 1 WL s z (statusAt i), i = 0 → ∀ k : Fin 4, HasWrite p.tr 5 k.val (statusByte k)

/-- A padded lane exits without a data store. Each active lane stores one
word, and all lanes reach an actual exit instruction in the decoded code. -/
def Body (Q : Prog Unit Nat Nat Loc Reg) (WL : Loc → Prop) (s : TState Reg)
    (i N : ℕ) (v : UInt64) : Prop :=
  ∃ z : TState Reg, Reach Q WL s z (if i < N then [(i, v)] else []) ∧
    z.fault = false ∧ (Q.env default).code[z.pc]? = some (none, .exit)

def Done (Q : Prog Unit Nat Nat Loc Reg) (WL : Loc → Prop) (s : TState Reg)
    (i N : ℕ) (v : UInt64) : Prop :=
  ∃ z, Prologue Q WL s z i ∧ Body Q WL z i N v

section

variable {Q : Prog Unit Nat Nat Loc Reg} {WL : Loc → Prop}
  {a b c : TState Reg} {i N : ℕ} {v : UInt64}

theorem Prologue.skip (r : Reach Q WL a b []) (h : i ≠ 0) : Prologue Q WL a b i := by
  obtain ⟨seg, _⟩ := r
  exact ⟨seg.weakenWritten (by rintro _ ⟨_, hx, _⟩; cases hx), fun he => (h he).elim⟩

theorem Prologue.zero (r : Reach Q WL a b []) (hi : i = 0)
    {sA : UInt64} {x y : Src Reg} (hf : b.fault = false)
    (hc : (Q.env default).code[b.pc]? = some (none, .st .weak (.sp .global) 4 x [y]))
    (hx : b.val (Q.env default) x = some sA.toNat) (hy : b.val (Q.env default) y = some 0)
    (he : (Q.env default).elems (.sp .global) 4 1 sA.toNat =
      some [(List.range 4).map fun j => .heap 5 j])
    (hw : ∀ j < 4, WL (.heap 5 j)) : Prologue Q WL a b.adv i := by
  obtain ⟨seg, _⟩ := r
  let post := PtxSeg.stHeap32 (P := Q) (numOut := 1) (writeLocs := WL) hf hc hx hy he (by decide) hw
  refine ⟨(seg.trans post (by rintro _ ⟨_, hx, _⟩; cases hx)).weakenWritten ?_, ?_⟩
  · rintro l (⟨_, hs, _⟩ | h)
    · cases hs
    · exact ⟨hi, h⟩
  · intro _ k
    apply HasWrite.append_right (tr1 := seg.tr) (tr2 := post.tr)
    refine ⟨0, (List.range 4).map fun j => .heap 5 (0+j), 0, k.val, rfl, ?_, ?_⟩
    · simp [k.isLt]
    · have := k.isLt
      unfold statusByte
      interval_cases k.val <;> decide

theorem Body.prepend (h : Body Q WL b i N v) (r : Reach Q WL a b []) :
    Body Q WL a i N v := by
  obtain ⟨z, h1, h2⟩ := h
  exact ⟨z, r.andThen h1, h2⟩

end

/-- Exact data writes by one lane. The ABI status store can occur on
either side of the data stores in the compiled instruction stream. -/
def Complete (Q : Prog Unit Nat Nat Loc Reg) (WL : Loc → Prop) (s : TState Reg)
    (i : ℕ) (writes : List (ℕ × UInt64)) : Prop :=
  ∃ z, ∃ seg : PtxSeg Q 1 WL s z (fun l => statusAt i l ∨ ∃ kv ∈ writes, dataAt kv.1 l),
    z.fault = false ∧ (Q.env default).code[z.pc]? = some (none, .exit) ∧
    (i = 0 → ∀ k : Fin 4, HasWrite seg.tr 5 k.val (statusByte k)) ∧
    ∀ kv ∈ writes, ∀ j < 8, HasWrite seg.tr 6 (8*kv.1+j) (wordByte kv.2 j)

section
variable {Q : Prog Unit Nat Nat Loc Reg} {WL : Loc → Prop} {a b c : TState Reg}
  {i N : ℕ} {v : UInt64} {ws : List (ℕ × UInt64)}

theorem Done.complete (h : Done Q WL a i N v) :
    Complete Q WL a i (if i < N then [(i,v)] else []) := by
  obtain ⟨z, ⟨first, hs⟩, u, ⟨body, hw⟩, hf, hc⟩ := h
  exact ⟨u, first.trans body (by
    rintro l ⟨_, j, _, rfl⟩ ⟨_, _, _, _, he⟩; cases he), hf, hc,
    fun h0 k => HasWrite.append_left (hs h0 k),
    fun kv hk j hj => HasWrite.append_right (hw kv hk j hj)⟩

theorem Complete.prepend (h : Complete Q WL b i ws) (r : Reach Q WL a b []) :
    Complete Q WL a i ws := by
  obtain ⟨s, _⟩ := r
  obtain ⟨z, p, hf, hc, hs, hw⟩ := h
  let pre : PtxSeg Q 1 WL a b (fun _ => False) := s.weakenWritten (by rintro _ ⟨_, h, _⟩; cases h)
  exact ⟨z, (pre.trans p (fun _ h => h.elim)).weakenWritten
    (fun _ h => h.elim False.elim id), hf, hc, fun h0 k => HasWrite.append_right (hs h0 k),
    fun kv hk j hj => HasWrite.append_right (hw kv hk j hj)⟩

theorem Complete.statusLast (body : Reach Q WL a b ws) (last : Prologue Q WL b c i)
    (hf : c.fault = false) (hc : (Q.env default).code[c.pc]? = some (none, .exit)) :
    Complete Q WL a i ws := by
  obtain ⟨s, hw⟩ := body
  obtain ⟨p, hs⟩ := last
  exact ⟨c, (s.trans p (by
    rintro l ⟨_, _, _, _, rfl⟩ ⟨_, _, _, he⟩; cases he)).weakenWritten
    (fun _ h => h.symm), hf, hc, fun h0 k => HasWrite.append_right (hs h0 k),
    fun kv hk j hj => HasWrite.append_left (hw kv hk j hj)⟩

end

theorem path_of_complete {i : ℕ} {ws : List (ℕ × UInt64)} {WL : Loc → Prop} {t : T}
    (d : Complete (lane P t) WL (P.env t).start i ws) :
    ∃ path : Path P 1 WL t,
      (∀ l, path.written l → statusAt i l ∨ ∃ kv ∈ ws, dataAt kv.1 l) ∧
      (i = 0 → ∀ k : Fin 4, HasWrite path.seg.tr 5 k.val (statusByte k)) ∧
      ∀ kv ∈ ws, ∀ j < 8, HasWrite path.seg.tr 6 (8*kv.1+j) (wordByte kv.2 j) := by
  obtain ⟨u, body, hf, hc, hs, hw⟩ := d
  let last := PtxSeg.exit (P := lane P t) (numOut := 1) (writeLocs := WL) hf hc
  let seg := body.trans last (fun _ _ h => h.elim)
  exact ⟨⟨_, _, seg, rfl⟩, fun _ h => h.elim id False.elim,
    fun hi k => HasWrite.append_left (hs hi k),
    fun kv hk j hj => HasWrite.append_left (hw kv hk j hj)⟩

/-- An ownership map accounts for every output word exactly once across
the grid. The number of words per lane can vary and may be zero. -/
structure Partition (work N : ℕ) (f : ℕ → UInt64) where
  writes : ℕ → List (ℕ × UInt64)
  owner : ℕ → ℕ
  unique : ∀ i kv, kv ∈ writes i → owner kv.1 = i
  cover : ∀ j < N, owner j < work ∧ (j, f j) ∈ writes (owner j)

private theorem Partition.same_lane {work N i j : ℕ} {f : ℕ → UInt64}
    (p : Partition work N f) {l : Loc}
    (h : statusAt i l ∨ ∃ kv ∈ p.writes i, dataAt kv.1 l)
    (h' : statusAt j l ∨ ∃ kv ∈ p.writes j, dataAt kv.1 l) : i = j := by
  rcases h with ⟨h, _, _, rfl⟩ | ⟨a, ha, u, hu, rfl⟩ <;>
    rcases h' with ⟨h', _, _, he⟩ | ⟨b, hb, v, hv, he⟩ <;> injection he <;> try omega
  · exact (p.unique i a ha).symm.trans
      ((congrArg p.owner (show a.1 = b.1 by omega)).trans (p.unique j b hb))

def Partition.single (N : ℕ) (f : ℕ → UInt64) : Partition N N f where
  writes i := if i < N then [(i,f i)] else []
  owner := id
  unique := by
    intro i kv h
    split at h
    · obtain rfl := List.mem_singleton.mp h; rfl
    · cases h
  cover := by intro j hj; simp [hj]

/-- The CUDA grid assigns column `i` in every row to global lane `i`. -/
def Partition.rows (work count : ℕ) (h : 0 < work) (f : ℕ → UInt64) :
    Partition work (count*work) f where
  writes i := if i < work then
      (List.range count).map (fun r => (r*work+i, f (r*work+i)))
    else []
  owner j := j % work
  unique := by
    intro i kv hi
    split at hi
    · rename_i hlt
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hi
      change (r*work+i) % work = i
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    · cases hi
  cover := by
    intro j hj
    have hm := Nat.mod_lt j h
    refine ⟨hm, ?_⟩
    rw [ite_eq_left hm]
    refine List.mem_map.mpr ⟨j/work, List.mem_range.mpr ((Nat.div_lt_iff_lt_mul h).mpr hj), ?_⟩
    rw [Nat.mul_comm, Nat.div_add_mod]

theorem execute_words [Finite T] {work N : ℕ} {out : ByteArray} {f : ℕ → UInt64}
    (hsize : out.size = 8*N)
    (hbytes : ∀ o (ho : o < out.data.size), out.data[o] = wordByte (f (o/8)) (o%8))
    (hsimple : ∀ t, bodyIsSimple (P.env t).code = true)
    (hinit : ∀ l, (P.init l).owed = false ∧ (Ordinary l → (P.init l).obj = false))
    (hspace : ∀ l, Ordinary l → P.space l ≠ .shared ∧ P.space l ≠ .tmem)
    (ix : T → ℕ) (hinj : Function.Injective ix) (hzero : ∃ t, ix t = 0)
    (hcover : ∀ i < work, ∃ t, ix t = i) (p : Partition work N f)
    (hdone : ∀ t, Complete (lane P t) (writable N) (P.env t).start (ix t) (p.writes (ix t))) :
    Executes P (fun _ : Fin 1 => 8*N) 0 (fun _ => out) := by
  choose path hpath using fun t => path_of_complete (hdone t)
  let S : Spec P 1 := ⟨writable N, path, fun t u l ht hu =>
    hinj (p.same_lane ((hpath t).1 l ht) ((hpath u).1 l hu)), hsimple, hinit, hspace⟩
  apply S.executes
  constructor
  · intro k
    obtain ⟨t, ht⟩ := hzero
    exact ⟨t, (hpath t).2.1 ht k⟩
  · rintro ⟨j, hj⟩
    obtain rfl : j = 0 := by omega
    refine ⟨hsize, ?_⟩
    intro o ho
    change o < 8*N at ho
    obtain ⟨hi, hkv⟩ := p.cover (o/8) (by omega)
    obtain ⟨t, ht⟩ := hcover _ hi
    rw [← ht] at hkv
    have hw := (hpath t).2.2 _ hkv (o%8) (by omega)
    dsimp only at hw
    have hlt : o < out.data.size := by change o < out.size; omega
    rw [show 8*(o/8)+o%8 = o by omega, ← hbytes o hlt] at hw
    exact ⟨t, hw⟩

end PtxSym.Grid
