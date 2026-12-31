import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Grid
import SigabaNeoStd.GPU.PTX.Native.Heap

/-!
# Aligned native pointers into shared device allocations

A buffer may start inside a key or workspace. Its address and its allocation
offset are separate, so a lane cannot silently treat the pointer as the
beginning of the allocation.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Address supplied by the caller and its position in the allocation. -/
structure Buffer where
  slot : ℕ
  offset : ℕ
  addr : ℕ

namespace Buffer

variable {p q : Buffer} {m n w i j v : ℕ} {heap : List Alloc} {l : Loc}

def Fits (p : Buffer) (heap : List Alloc) (n : ℕ) :=
  p.addr % 8 = 0 ∧ ∃ a, heap[p.slot]? = some a ∧
    a.base + p.offset = p.addr ∧ p.offset + n ≤ a.size

def field (p : Buffer) (w i : ℕ) := bytes p.slot (p.offset+w*i) w

def initialized (p : Buffer) (M : Mem) (w i v : ℕ) :=
  v < 2^(8*w) ∧ ∀ j < w, M (.heap p.slot (p.offset+w*i+j)) = .num (bits v (8*j) 8)

/-- Only the bytes in the actual write set will be observable here. -/
def image (p : Buffer) (w : ℕ) (f : ℕ → ℕ) : Mem
  | .heap _ b => .num (bits (f ((b-p.offset)/w) % 2^(8*w)) (8*((b-p.offset)%w)) 8)
  | _ => .leftover

def outside (p : Buffer) (l : Loc) := ∀ b, l ≠ .heap p.slot b

theorem apart (hi : p.field w i l) : ¬p.outside l := by
  obtain ⟨j,_,rfl⟩ := hi
  exact fun h => h _ rfl

theorem unique (hi : p.field w i l) (hj : p.field w j l) : i = j := by
  obtain ⟨a,ha,rfl⟩ := hi
  obtain ⟨b,hb,h⟩ := hj
  have e := (Loc.heap.inj h).2
  apply bytes.unique (k := 0) (l := .heap 0 (w*i+a)) (w := w) (i := i) (j := j)
  · exact ⟨a,ha,rfl⟩
  · exact ⟨b,hb,congrArg _ (by omega : w*i+a = w*j+b)⟩

theorem disjoint (h : p.slot ≠ q.slot) (hi : p.field w i l) : q.outside l := by
  obtain ⟨j,_,rfl⟩ := hi
  exact fun _ e => h (Loc.heap.inj e).1

variable {lanes x y z : ℕ} {args : List ℕ} {d : KDecoded} {t : Lanes lanes x y z}
  {R : WriteSet}

theorem Fits.top (hp : p.Fits heap n) (ha : (shape lanes x y z args heap).Admits d) :
    p.addr + n ≤ 2^64 := by
  obtain ⟨_,a,h,e,h'⟩ := hp
  have hmax := ha.2.2.2.2.1 a (List.mem_of_getElem? h)
  omega

theorem Fits.ptr (hp : p.Fits heap n) (ha : (shape lanes x y z args heap).Admits d)
    (hn : 0 < n) : p.addr < 2^64 :=
  (Nat.lt_add_of_pos_right hn).trans_le (hp.top ha)

theorem address (hp : p.Fits heap n) (ha : (shape lanes x y z args heap).Admits d)
    (hd : (d.vars 0).vars.filter (·.space == .global) = [])
    (hw : w = 4 ∨ w = 8) (hi : w*i+w ≤ n) (t : Lanes lanes x y z) :
    (((shape lanes x y z args heap).prog d).env t).elems (.sp .global) w 1 (addPtr p.addr (w*i)).toNat =
      some [(List.range w).map fun j => .heap p.slot (p.offset+w*i+j)] := by
  obtain ⟨hal,a,h,e,h'⟩ := hp
  have hmax := ha.2.2.2.2.1 a (List.mem_of_getElem? h)
  have al : (a.base+(p.offset+w*i)) % w = 0 := by
    rw [← Nat.add_assoc,e,Nat.add_mul_mod_self_left]
    rcases hw with rfl|rfl <;> omega
  rw [Native.add_val (by omega), ← e,Nat.add_assoc]
  exact globalOfNoGlobals hd ha _ _ h (by omega) al (by omega)

theorem load (hp : p.Fits heap n) (ha : (shape lanes x y z args heap).Admits d)
    (hd : (d.vars 0).vars.filter (·.space == .global) = [])
    (hw : w = 4 ∨ w = 8) (hi : w*i+w ≤ n) (t : Lanes lanes x y z)
    (hr : ∀ l, p.field w i l → R l) (hv : p.initialized ((shape lanes x y z args heap).init d) w i v) :
    Load (((shape lanes x y z args heap).prog d).env t) R ((shape lanes x y z args heap).init d) (.sp .global)
      w (addPtr p.addr (w*i)).toNat v :=
  Load.of_map (address hp ha hd hw hi t) (fun j hj => hr _ ⟨j,hj,rfl⟩) hv.1 hv.2

theorem store (hp : p.Fits heap n) (ha : (shape lanes x y z args heap).Admits d)
    (hd : (d.vars 0).vars.filter (·.space == .global) = [])
    (hw : w = 4 ∨ w = 8) (hi : w*i+w ≤ n) (t : Lanes lanes x y z) (f : ℕ → ℕ) :
    Store (((shape lanes x y z args heap).prog d).env t) (p.image w f) (.sp .global)
      w (addPtr p.addr (w*i)).toNat (f i) (p.field w i) := by
  refine Store.of_map (address hp ha hd hw hi t) ?_ (fun _ => Iff.rfl) ?_
  · intro a b e
    exact Nat.add_left_cancel (Loc.heap.inj e).2
  · intro j hj
    rw [image,Nat.add_assoc,Nat.add_sub_cancel_left,Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt hj,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]

end Buffer

variable {lanes x y z : ℕ} {heap : List Alloc} {args : List ℕ} {d : KDecoded}
  {a : Buffer} {b : ℕ} {name : String} {R : WriteSet}

theorem pointer (t : Lanes lanes x y z) (h : a.addr < 2^64)
    (ro : ∀ n i, R (.byte n none i))
    (find : ((d.params.zip args).find? (·.1.name == name)).map Prod.snd = some a.addr)
    (loc : ∀ j al, j < 8 → 8 % al = 0 → j % al = 0 →
      (d.vars 0).locate t.1.val t.2.val .param al (b+j) = some (.byte name none j)) :
    Load (((shape lanes x y z args heap).prog d).env t) R ((shape lanes x y z args heap).init d)
      (.sp .param) 8 b (u a.addr).toNat := by
  obtain ⟨⟨v,m⟩,he,e⟩ := Option.map_eq_some_iff.mp find
  change m = a.addr at e
  subst m
  rw [toNat_ofNat_lt h]
  refine Load.of_map (f := fun j => .byte name none j) (elems ?_ ?_)
    (fun j _ => ro _ _) h ?_
  · exact loc 0 8 (by decide) (by decide) (by decide)
  · exact fun j hj => loc j 1 hj (by decide) (Nat.mod_one _)
  · intro j _
    simp [KLaunch.init,Loc.init,shape,he]

def param (name : String) (i : ℕ) : Var :=
  ⟨name,.param,262144*(i+1),8,8,[]⟩

abbrev NativeParam (lanes x y z : ℕ) (d : KDecoded) (args : List ℕ) (heap : List Alloc) (t : Lanes lanes x y z)
    (R : WriteSet) (b v : ℕ) :=
  Load (((shape lanes x y z args heap).prog d).env t) R ((shape lanes x y z args heap).init d)
    (.sp .param) 8 b (u v).toNat

abbrev Param (x y : ℕ) := NativeParam 256 x y 1

theorem arg0 {n₁ : String} {rest : List Var} (t : Lanes lanes x y z) (ha : a.addr < 2^64)
    (ro : ∀ n i, R (.byte n none i))
    (hd : (d.vars 0).vars = param n₁ 0 :: rest)
    (find : ((d.params.zip args).find? (·.1.name == n₁)).map Prod.snd = some a.addr) :
    NativeParam lanes x y z d args heap t R 262144 a.addr := by
  refine pointer t ha ro find ?_
  intro j al hj hp hj'
  unfold Vars.locate
  rw [hd]
  simp [param,hp,hj',
    show 262144+j < 262144+8 by omega]

theorem arg1 {n₁ n₂ : String} {rest : List Var} (t : Lanes lanes x y z) (ha : a.addr < 2^64)
    (ro : ∀ n i, R (.byte n none i))
    (hd : (d.vars 0).vars = param n₁ 0 :: param n₂ 1 :: rest)
    (find : ((d.params.zip args).find? (·.1.name == n₂)).map Prod.snd = some a.addr) :
    NativeParam lanes x y z d args heap t R 524288 a.addr := by
  refine pointer t ha ro find ?_
  intro j al hj hp hj'
  unfold Vars.locate
  rw [hd]
  simp [param,hp,hj',
    show ¬524288+j < 262144+8 by omega,
    show 524288+j < 524288+8 by omega]

theorem arg2 {n₁ n₂ n₃ : String} {rest : List Var} (t : Lanes lanes x y z) (ha : a.addr < 2^64)
    (ro : ∀ n i, R (.byte n none i))
    (hd : (d.vars 0).vars = param n₁ 0 :: param n₂ 1 :: param n₃ 2 :: rest)
    (find : ((d.params.zip args).find? (·.1.name == n₃)).map Prod.snd = some a.addr) :
    NativeParam lanes x y z d args heap t R 786432 a.addr := by
  refine pointer t ha ro find ?_
  intro j al hj hp hj'
  unfold Vars.locate
  rw [hd]
  simp [param,hp,hj',
    show ¬786432+j < 262144+8 by omega,
    show ¬786432+j < 524288+8 by omega,
    show 786432+j < 786432+8 by omega]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
