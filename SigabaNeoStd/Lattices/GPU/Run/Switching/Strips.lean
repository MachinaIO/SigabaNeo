import SigabaNeoStd.Lattices.GPU.Run.Switching.ColumnIO

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! Assemble a proof for an unrolled sequence without trusting a
particular register allocation or the order of the memory accesses. -/

def check8 (f : Fin 8 → Prop → Prop) (q : Prop) :=
  f 0 (f 1 (f 2 (f 3 (f 4 (f 5 (f 6 (f 7 q)))))))

theorem all8 {A : Fin 8 → Prop} {Q : Prop} (a : ∀ i, A i) (q : Q) :
    check8 (fun i s => A i ∧ s) Q :=
  ⟨a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7,q⟩

theorem pair8 {A B : Fin 8 → Prop} {Q : Prop} (a : ∀ i, A i) (b : ∀ i, B i) (q : Q) :
    check8 (fun i s => A i ∧ B i ∧ s) Q :=
  ⟨a 0,b 0,a 1,b 1,a 2,b 2,a 3,b 3,a 4,b 4,a 5,b 5,a 6,b 6,a 7,b 7,q⟩

theorem four8 {A B C D : Fin 8 → Prop} {Q : Prop}
    (a : ∀ i, A i) (b : ∀ i, B i) (c : ∀ i, C i) (d : ∀ i, D i) (q : Q) :
    check8 (fun i s => A i ∧ B i ∧ C i ∧ D i ∧ s) Q :=
  ⟨a 0,b 0,c 0,d 0,a 1,b 1,c 1,d 1,a 2,b 2,c 2,d 2,a 3,b 3,c 3,d 3,
   a 4,b 4,c 4,d 4,a 5,b 5,c 5,d 5,a 6,b 6,c 6,d 6,a 7,b 7,c 7,d 7,q⟩

def Contains (a : Tile) (k c : ℕ) (v : Values) (M : Mem) :=
  ∀ i < 2048, hasWord M k (a.word c i) (v (a.word c i))

variable {a : Tile} {k b : ℕ} {M N : Mem} {v : Values} {l : Loc}

theorem Contains.copy (h : Contains a k b v M) (eq : ∀ l, strip a k b l → M l = N l) :
    Contains a k b v N :=
  fun i hi => (h i hi).copy (fun _ z => eq _ ⟨i,hi,z⟩)

theorem strip.heap (h : strip a k b l) (c : ℕ) : ¬space "smem" c l := by
  obtain ⟨_,_,h⟩ := h
  exact fun s => s.heap h

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}

theorem colShared (D : Device p P x L) (h : holds "smem" .column t.1 v M) (r : Fin 8) :
    Load (P.env t) (uses .column t.1) M (.sp .shared) 8
      (low32 (u (addressOf .column (pid t.2 r)))).toNat (v (pid t.2 r)).toNat := by
  rw [Column.shared_low]
  have hi := pid8_lt t.2 r.isLt
  exact h.load (D.array t) hi (fun _ e => .inr ⟨_,hi,e⟩)

theorem putColumn (D : Device p P x L) (h : holds "smem" .column t.1 v N) (r : Fin 8) :
    Store (P.env t) N (.sp .shared) 8 (low32 (Column.shared t.2 r)).toNat
      (v (pid t.2 r)).toNat (cell "smem" .column t.1 (pid t.2 r)) := by
  rw [Column.shared_eq,Column.shared_low]
  exact h.store (D.array t) (pid8_lt t.2 r.isLt)

theorem columnWeight {R : WriteSet} (D : Device p P x L) (mem : Stable P M) (t : GridId p)
    (hj : j < m.tables p.l) (inc : ∀ l, ro 1 l → R l) (i : ℕ) (hi : i ≤ 40976)
    (r : Fin 8) :
    let pos := Tile.column.pos t.1 (pid t.2 r)
    Load (P.env t) R M .generic 8 (off (Column.weight L j pos) (8*i)).toNat
      (p.limb j (i+pos)).toNat := by
  intro pos
  have hp : pos < 8192 := Tile.column.pos_lt _ (pid8_lt t.2 r.isLt)
  rw [Column.weight_eq L (hj.trans_le p.tables_le) hp]
  exact D.table mem t hj (by omega) inc

theorem afterLine (D : Device p P x L) (t : GridId p) (hc : t.1.val < 4*p.rows)
    (h : Contains .column 3 t.1 v M) (r : Fin 8) :
    Load (P.env t) (inputs (strip .column 3 t.1)) M (.sp .global) 8
      (Column.location L t.1 t.2 r).toNat
      (v (Tile.column.word t.1 (pid t.2 r))).toNat := by
  rw [Column.location_eq L t r]
  have hi := pid8_lt t.2 r.isLt
  exact D.readScratch t (Tile.column.word_lt hc hi) (h _ hi) (fun _ q => .inr ⟨_,hi,q⟩)

def secondInput (p : Param m) (x : Data) (c i : ℕ) :=
  p.localView x (Tile.column.word c i)

def stage2Input {m : Mode} (p : Param m) (x : Data) (t : GridId p) :=
  let j := p.invLimb t.1
  let q := p.q j
  let head := match m with
    | .up _ => [q]
    | .down _ => [q,p.limb j 4,p.limb j 5]
  head ++ each t.2 (secondInput p x t.1) ++ [q]

def stage2Output (p : Param m) (x : Data) (t : GridId p) :=
  (List.range 8).flatMap fun r =>
    let i := pid t.2 r
    let k := Tile.column.pos t.1 i
    let j := p.invLimb t.1
    [p.limb j (40976+k),p.outerInv x t.1 i,p.limb j (32784+k)]

def secondRoute (p : Param m) (c : Fin p.grid) :=
  if c.val < 4*p.rows then Route.through .column (strip .column 3 c) else Route.idle

def secondEnd : Mode → ℕ
  | .up _ => 1904
  | .down _ => 1912

def secondBegin : Mode → ℕ
  | .up _ => 876
  | .down _ => 825

theorem inactive2 (D : Device p P x L) {y : State (GridId p)}
    (init : At c y (secondBegin m) (post1 p L))
    (hc : ¬c.val < 4*p.rows) :
    Result P c .idle 3 (p.coeffView x) (secondEnd m) (pre2 p L) y := by
  refine Result.idle D (by cases m <;> rfl) init ?_
  intro t s ht hs
  let pred := match m with | .up _ => 800 | .down _ => 749
  have e : look (post1 p L t) pred = some 1 := by
    have he : 4*p.rows ≤ t.1.val := by rw [show t.1 = c from ht];omega
    cases m <;> simp only [post1,ite_eq_left he] <;> rfl
  obtain ⟨z,g,hz⟩ := taken (R := ro 1) (M := y.mem) (N := y.mem) (dest := secondEnd m)
    hs (D.codeEq t) (by cases m <;> rfl) e (by decide)
  have sub : Live (post1 p L t) (pre2 p L t) := by cases m <;> live
  exact ⟨z,g,hz.sub sub.sub⟩

def expectValues (q : Prop) : List UInt64 → Prop
  | [] => q
  | x::xs => some x = some x ∧ expectValues q xs

theorem keepValues (xs : List UInt64) {q : Prop} (done : q) : expectValues q xs := by
  induction xs with
  | nil => exact done
  | cons x xs ih => exact ⟨rfl,ih⟩

def unscale {m : Mode} (p : Param m) (c i : ℕ) (v : UInt64) :=
  let j := p.invLimb c
  let k := Tile.column.pos c i
  let q := p.q j
  let a := (machine true).mul q v (p.limb j (32784+k)) (p.limb j (40976+k))
  let y := match m with
    | .up _ => a
    | .down _ => (machine false).mul q a (p.limb j 4) (p.limb j 5)
  y - chooseLt (shrw 64 q 1) y q 0

theorem unscale_eq (p : Param m) (c i : ℕ) (v : UInt64) :
    unscale p c i v = p.untwist c i v := by
  unfold unscale
  rw [machine_eq]
  cases m <;> simp only [machine_eq,choose_eq] <;> rfl

theorem saveSecond (D : Device p P x L) (M : Mem) (t : GridId p)
    (hc : t.1.val < 4*p.rows) (r : Fin 8) :
    let i := pid t.2 r
    Store (P.env t) (record M 3 (p.coeffView x)) (.sp .global) 8
      (address (u L.scratchAddr) (Tile.column.word t.1 i)).toNat
      (unscale p t.1 i (p.outerInv x t.1 i)).toNat (globalCell .column 3 t.1 i) := by
  intro i
  have hi := pid8_lt t.2 r.isLt
  rw [unscale_eq]
  have h := D.storeScratch t (Tile.column.word_lt hc hi) (recorded M 3 _ (p.coeffView x))
  rw [Param.coeffView,Tile.owner_word _ _ hi,Tile.index_word _ _ hi] at h
  exact h

end SigabaNeo.Lattices.GPU.Switching
