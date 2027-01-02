import SigabaNeoStd.Lattices.GPU.Runtime.SampleCycle
import SigabaNeoStd.Lattices.GPU.Runtime.SampleTape
import SigabaNeoStd.Lattices.GPU.Runtime.Traverse
import SigabaNeoStd.Lattices.GPU.Runtime.Negacyclic
import SigabaNeoStd.Lattices.GPU.Runtime.Permutation

namespace SigabaNeo.Lattices.GPU.Runtime.Sample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4100000

/-! One signed integer per polynomial coefficient, either returned verbatim
or mapped into every CRT limb. No randomness is shared across coefficients. -/

structure Format where
  s : Shape
  compact : Bool
  args : List ℕ
  words : ℕ
  coins : ℕ → ℕ

namespace Format
open Reduction DoubleWord Regs Coord
local notation "B" => (2^64 : ℕ)

def work (p : Format) := p.s.polys*p.s.degree
def count (p : Format) := if p.compact then p.work else p.s.count
def width (p : Format) := if p.compact then 8 else p.s.width
def call (p : Format) : Invocation 0 :=
  ⟨p.work,p.s.params p.args,![],p.width,p.count,tape p.work p.words p.coins,0⟩
def owner (p : Format) (x : ℕ) :=
  if p.compact then x else x/p.s.degree/p.s.limbs*p.s.degree+p.s.j x
def value (p : Format) (word : ℕ → ℕ) (x : ℕ) :=
  if p.compact then word x else signed (word (p.owner x)) (p.s.q x)
def start (p : Format) (i : ℕ) := i/p.s.degree*p.s.limbs
def dst (p : Format) (i k : ℕ) := (p.start i+k)*p.s.degree+p.s.j i
def residue (p : Format) (word : ℕ → ℕ) (i k : ℕ) := signed (word i) (p.s.modulus k)

variable {p : Format} {i j k x : ℕ} {A M : Mem} {R W : Loc → Prop}
  {P : Machine p.call.Id} {t : p.call.Id} {word : ℕ → ℕ}

theorem pos (h : p.s.Valid) : 0 < p.work := Nat.mul_pos h.polys h.degree
theorem limit (h : p.s.Valid) : p.work < 2^62 :=
  (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h.limbs)).trans_lt h.bound
theorem small (h : p.s.Valid) (b : i < p.work) : i < B := b.trans ((limit h).trans (by decide))
theorem size_eq (h : p.s.Valid) :
    low (low p.s.cols p.s.rows) p.s.degree = p.call.work := by
  rw [low_eq,low_eq,Nat.mod_mul_mod,Nat.mul_comm p.s.cols]
  exact Nat.mod_eq_of_lt ((limit h).trans (by decide : 2^62 < B))

theorem total (h : p.s.Valid) (x : ℕ) (hx : x < p.count) : p.owner x < p.work := by
  rw [owner]
  unfold count at hx
  split
  · rw [ite_eq_left ‹_›] at hx;exact hx
  · rw [ite_eq_right ‹_›,Shape.count,Shape.stride,Nat.mul_comm p.s.degree,← Nat.mul_assoc] at hx
    exact pack (unpack (unpack hx h.degree) h.limbs) (h.j x)

theorem layout (h : p.s.Valid) (hi : i < p.work) (hk : k < p.s.limbs) :
    p.dst i k < p.s.count := by
  rw [Shape.count,Shape.stride,Nat.mul_comm p.s.degree,← Nat.mul_assoc]
  exact pack (pack (unpack hi h.degree) hk) (h.j i)

theorem recover (h : p.s.Valid) (c : p.compact = false) (i : ℕ) (hk : k < p.s.limbs) :
    p.owner (p.dst i k) = i ∧ p.s.limb (p.dst i k) = k := by
  simp only [owner,c,Bool.false_eq_true,ite_false,dst,start,Shape.limb,Shape.j,
    packedDiv _ (Nat.mod_lt i h.degree),packedMod _ (Nat.mod_lt i h.degree),packedDiv _ hk,
    packedMod _ hk,Nat.div_add_mod',and_self]

theorem all (h : p.s.Valid) (c : p.compact = false) (x : ℕ) :
    p.dst (p.owner x) (p.s.limb x) = x := by
  simp only [owner,c,Bool.false_eq_true,ite_false,dst,start,Shape.limb,Shape.j,
    packedDiv _ (Nat.mod_lt x h.degree),packedMod _ (Nat.mod_lt x h.degree),Nat.div_add_mod']

theorem value_eq (h : p.s.Valid) (c : p.compact = false) (word : ℕ → ℕ) (i : ℕ)
    (hk : k < p.s.limbs) : p.value word (p.dst i k) = p.residue word i k := by
  obtain ⟨a,b⟩ := recover h c i hk
  simp only [value,c,Bool.false_eq_true,ite_false,Shape.q,a,b,residue]

theorem field (h : p.s.Valid) (hk : k < p.s.limbs) :
    0 < p.s.modulus k ∧ p.s.modulus k ≤ B :=
  ⟨lt_of_lt_of_le (by decide : 0 < 2) (h.moduli _ hk).1,(h.moduli _ hk).2.trans h.limit⟩

abbrev owns (p : Format) (h : p.s.Valid) :=
  (Jobs.gather (p:=p.call) p.owner (total h)).owns

abbrev complete (p : Format) (h : p.s.Valid) (word : ℕ → ℕ) (A M : Mem)
    (R : Loc → Prop) (i : ℕ) :=
  Emitted p.call (p.value word) A M R (p.owns h i) (fun x => x < p.count ∧ p.owner x = i)

theorem compactStore (h : p.s.Valid) (c : p.compact = true) (hi : i < p.work)
    (r : Accesses P.init M R) (own : ∀ l, p.owns h i l → W l) {s z : Thread}
    (path : p.call.width = 8 → i < p.call.count →
      (∀ l, bytes 6 (p.call.width*i) p.call.width l → W l) →
      Through P t R W M s (Word.put M 6 (p.width*i) p.width (word i)) z) :
    ∃ N, Through P t R W M s N z ∧ p.complete h word P.init M R i N := by
  have count : i < p.call.count := by change i < p.count;simpa [Format.count,c] using hi
  have width : p.call.width = 8 := by change p.width = 8;simp [Format.width,c]
  have allow : ∀ l, bytes 6 (p.call.width*i) p.call.width l → p.owns h i l :=
    fun _ w => ⟨_,count,by simp [owner,c],w⟩
  have init : Emitted p.call (p.value word) P.init M R (p.owns h i) (fun _ => False) M :=
    Emitted.empty r (fun _ => id)
  refine ⟨_,path width count (fun l w => own _ (allow l w)),init.put count allow ?_ ?_⟩
  · change word i % _ = p.value word i % _
    simp only [value,c,ite_true];rfl
  · intro j a;exact .inl (by simpa [owner,c] using a.2)

def put (p : Format) (word : ℕ → ℕ) (i k : ℕ) (M : Mem) :=
  Word.put M 6 (p.width*p.dst i k) p.width (p.residue word i k)

theorem expand (h : p.s.Valid) (c : p.compact = false) (hi : i < p.work)
    (r : Accesses P.init M R) (own : ∀ l, p.owns h i l → W l) (head : ℕ → Thread)
    (step : ∀ k, k < p.s.limbs → ∀ N, Accesses P.init N R →
      (∀ l, bytes 6 (p.call.width*p.dst i k) p.call.width l → W l) →
      Through P t R W N (head k) (p.put word i k N) (head (k+1))) :
    ∃ N, Through P t R W M (head 0) N (head p.s.limbs) ∧ p.complete h word P.init M R i N := by
  let done := fun k => Emitted p.call (p.value word) P.init M R (p.owns h i)
    (fun x => ∃ j < k, x = p.dst i j)
  suffices ∃ N, Through P t R W M (head 0) N (head p.s.limbs) ∧ done p.s.limbs N by
    obtain ⟨N,run,out⟩ := this
    refine ⟨N,run,out.shrink (fun x b => ⟨_,h.limb x,?_⟩)⟩
    rw [← b.2,all h c]
  refine loopMemory head done (Nat.zero_le _) (Emitted.empty r (by simp)) ?_
  intro k _ hk N a
  have b : p.dst i k < p.call.count := by
    change _ < p.count;simpa [count,c] using layout h hi hk
  have allow : ∀ l, bytes 6 (p.call.width*p.dst i k) p.call.width l → p.owns h i l :=
    fun _ w => ⟨_,b,(recover h c i hk).1,w⟩
  refine ⟨_,step k hk N a.access (fun _ w => own _ (allow _ w)),a.put b allow ?_ ?_⟩
  · change p.residue word i k % _ = p.value word (p.dst i k) % _
    rw [value_eq h c word i hk];rfl
  · rintro _ ⟨j,b,rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp b with lt|rfl
    · exact .inr ⟨_,lt,rfl⟩
    · exact .inl rfl

def indexWord (p : Format) (i : ℕ) := low (divWord i p.s.degree (inverse p.s.degree)) p.s.limbs

theorem index_eq (h : p.s.Valid) (hi : i < p.work) : p.indexWord i = p.start i := by
  have b := (Nat.mul_le_mul_right p.s.limbs (unpack hi h.degree).le)
  have a : p.s.polys*p.s.limbs ≤ p.s.count := by
    rw [Shape.count,Shape.stride]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h.degree)
  rw [indexWord,div_eq (small h hi) h.degree h.small.2.2.1,low_eq]
  exact Nat.mod_eq_of_lt ((b.trans a).trans_lt (h.bound.trans (by decide : 2^62 < B)))

theorem pos_eq (h : p.s.Valid) (hi : i < p.work) :
    modWord i p.s.degree (inverse p.s.degree) = p.s.j i :=
  mod_eq (small h hi) h.degree h.small.2.2.1

theorem dst_eq (h : p.s.Valid) (hi : i < p.work) (hk : k < p.s.limbs) :
    plus (low (plus (p.start i) k) p.s.degree) (p.s.j i) = p.dst i k := by
  simp only [plus_eq,low_eq,base,Nat.mod_add_mod,Nat.mod_mul_mod]
  exact Nat.mod_eq_of_lt ((layout h hi hk).trans (h.bound.trans (by decide : 2^62 < B)))

theorem advance (h : p.s.Valid) (hk : k < p.s.limbs) :
    plus k 1 = k+1 ∧ IntOp.taken (IntOp.ltU 64 (plus k 1) p.s.limbs) =
      decide (k+1 < p.s.limbs) := by
  have b := Nat.lt_of_le_of_lt hk h.small.2.2.2.1
  exact ⟨BitOps.inc b,by rw [BitOps.inc b,IntOp.lt_branch b h.small.2.2.2.1]⟩

theorem store {L : PtxHeapLayout 0 1} {C : List PInstr} {j : ℕ}
    (h : p.s.Valid) (c : p.compact = false) (d : Device p.call P L C)
    (hi : i < p.work) (hk : k < p.s.limbs) (w : p.s.width = 2^j) (b : j = 2 ∨ j = 3)
    (own : ∀ l, bytes 6 (p.call.width*p.dst i k) p.call.width l → W l)
    (t : p.call.Id) (M : Mem) (word : ℕ → ℕ) :
    Written W M (p.put word i k M) (Store (P.env t) (p.put word i k M) .generic (2^j)
      (IntOp.ptr (L.outAddrs 0) (p.dst i k) j) (p.residue word i k)) := by
  have count : p.dst i k < p.call.count := by
    change _ < p.count;simpa [count,c] using layout h hi hk
  have width : p.call.width = 2^j := by change p.width = _;simpa [width,c] using w
  exact storeAt (d.io t) count width b own (.inl rfl) M _

end Format
end SigabaNeo.Lattices.GPU.Runtime.Sample
