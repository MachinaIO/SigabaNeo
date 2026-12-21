import ExpLUT.HelperInputs

/-! Exact global inputs and local access order of the two schedules.
Only the optional in-place reads can overlap the destination. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
namespace Helper
open Mac (Field)

def Lane.Apart (p : Lane) (a k : Nat) :=
  a+k ≤ p.dst ∨ p.dst+p.count*bytes p.L ≤ a

def WordAt (u : ByteMemory) (a v : Nat) := ∀ j < 8, u (a+j) = some (byteOf v j)


def Lane.rootAt (p : Lane) (j z : Nat) :=
  if z = 32 then p.ring + 1040*p.L + 16*j else p.ring + 16*p.L + 512*j + 16*z

def reciprocal (L : Nat) := if L = 4 then 6912 else 15456
def residue (L : Nat) := if L = 4 then 6976 else 15568

structure Resident (p : Lane) (u : ByteMemory) : Prop where
  ring : p.ring % 8 = 0
  src : ∀ k < 6*p.L, p.origin k % 8 = 0
  mat : ∀ k < 6*p.L, p.fromMatrix k % 8 = 0
  ringApart : p.Apart p.ring 16000
  srcApart : ∀ k < 6*p.L, p.Apart (p.origin k) (128*p.L)
  matApart : ∀ k < 6*p.L, p.Apart (p.fromMatrix k) 128
  modulus : ∀ j < p.L, WordAt u (p.ring+8*j) (p.q j)
  inverse : ∀ j < p.L, WordAt u (p.ring+8*j+reciprocal p.L) (B/p.q j)
  rem : ∀ j < p.L, WordAt u (p.ring+8*j+residue p.L) (B%p.q j)
  input : ∀ k < 6*p.L, ∀ j < p.L, ∀ z < 16, WordAt u (p.origin k+128*j+8*z) (p.helper k j z)
  matrix : ∀ k < 6*p.L, ∀ z < 16, WordAt u (p.fromMatrix k+8*z) (p.x k z)
  root : ∀ j < p.L, ∀ z ≤ 32, WordAt u (p.rootAt j z) ((p.tower 0 j).weight z)
  shoup : ∀ j < p.L, ∀ z ≤ 32, WordAt u (p.rootAt j z+8) ((p.tower 0 j).pre z)
  prior : p.online → ∀ j < p.L, ∀ z < 16, WordAt u (p.dst+p.offset+8*(16*j+z)) (p.old j z)

def globalInput : Field → Bool
  | .q | .recip | .residue => true
  | .weight z | .pre z => z ≤ 32
  | .src i => i < 16
  | .digit _ | .acc _ => false

variable {p : Lane} {h : Heap} {m n : Bytes} {u : ByteMemory} {j : Nat}

private theorem globalMap (p : Lane) (h : Heap) (al a : Nat) :
    (p.env h).locate (.sp .global) al a = if a%al = 0 then location h a else none := by
  change ((p.batch 0).launch h).allocLoc al a = _
  simp [KLaunch.allocLoc,location,Batch.launch,Nat.mod_one]

private theorem fetch {a b k v : Nat} (ok : p.Ready) (st : Stable h u m)
    (aligned : a%8 = 0) (apart : p.Apart b k ∨ (b = p.dst+p.offset ∧ k = bytes p.L)) (lo : b ≤ a) (hi : a+8 ≤ b+k)
    (bound : v < B) (data : WordAt u a v) :
    Runs p h m [.read (.sp .global) 8 a v] m := by
  rw [← st.2] at data
  obtain ⟨room,read⟩ := replay_read_span (k := 8) (p.batch 0) bound data
  have loc := replay_span (globalMap p h) room (by decide) aligned
  have pass : (span h a 8).all (Dense.checkByte h 32 p.i (p.read h)) = true := by
    apply replay_span_check room
    intro z q h1 h2
    simp [Lane.read,Dense.readsByte,ok.active,Lane.out]
    rcases apart with apart | ⟨rfl,rfl⟩
    case inr =>
      left
      simp [Dense.ownsByte,ok.active,denseArray]
      unfold Lane.offset at lo hi
      omega
    right
    unfold Dense.outside
    apply decide_eq_true
    rcases apart with left|right
    · left; change absAddr h z q < p.dst; omega
    · right; left; change p.dst+p.count*bytes p.L ≤ absAddr h z q; omega
  have accept : (span h a 8).all (Dense.checkLoad h 32 p.i (p.read h)) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    simp [Dense.checkLoad,List.all_eq_true.mp pass x hx]
  refine Runs.one ⟨bound,_,loc⟩ ?_
  change readLE (p.init h) m _ = _ at read
  simp [Checked.commit,Lane.accept,Access.record,locations,loc,Dense.checkEvent,
    accept,publish,event,read]


end Helper
open Helper
variable {p : Lane} {h : Heap} {m : Bytes} {u : ByteMemory} {j k z : Nat}

theorem helper_mod (ok : p.Ready) (data : Resident p u) (st : Stable h u m)
    (hj : j < p.L) : Runs p h m [p.mod j] m := by
  have := data.ring
  have q := ok.modulus j hj
  apply fetch ok st (by omega) (.inl data.ringApart) (by omega) _ (by unfold B; omega) (data.modulus _ hj)
  rcases ok.shape with a|a <;> omega

theorem helper_mat (ok : p.Ready) (data : Resident p u) (st : Stable h u m)
    (hk : k < 6*p.L) (hz : z < 16) : Runs p h m [p.sourceAt k z] m := by
  have := data.mat _ hk
  have q := ok.modulus _ (helper_sizes ok hk).2.2.1
  have x := ok.canonical _ hk _ hz
  exact fetch ok st (by omega) (.inl (data.matApart _ hk)) (by omega) (by omega)
    (by unfold B; omega) (data.matrix _ hk _ hz)

theorem helper_prior (ok : p.Ready) (data : Resident p u) (st : Stable h u m)
    (aligned : p.dst%8 = 0) (onl : p.online) (hj : j < p.L) (hz : z < 16) :
    Runs p h m [p.readOld j z] m := by
  have q := ok.modulus j hj
  have x := ok.old onl _ hj _ hz
  have align : p.offset % 8 = 0 := by simp [Lane.offset,bytes,Switch.bytes,Nat.mul_mod]
  exact fetch ok st (by omega) (.inr ⟨rfl,rfl⟩) (by omega)
    (by unfold Helper.bytes Switch.bytes; omega) (by unfold B; omega) (data.prior onl _ hj _ hz)

private theorem baseShift {b j x : Nat} (hb : b+16000 ≤ B) (hj : j < 7) (hx : x ≤ 512) :
    AluOp.apply (.add 64) [b,AluOp.apply (.mulWide 32 true) [j,x]] = b+x*j := by
  have h := Nat.mul_le_mul hx (show j ≤ 7 by omega)
  have eq : AluOp.apply (.mulWide 32 true) [j,x] = x*j := by
    change ofInt 64 (toInt 32 j * toInt 32 x) = _
    rw [show toInt 32 j = ↑j by unfold toInt; split <;> omega,
      show toInt 32 x = ↑x by unfold toInt; split <;> omega,mul_comm,← Int.natCast_mul]
    unfold ofInt; omega
  rw [eq]
  unfold B at hb
  exact Nat.mod_eq_of_lt (by omega : b+x*j < 2^64)

theorem helper_fetch (ok : p.Ready) (data : Resident p u) (st : Stable h u m)
    (hk : k < 6*p.L) (hj : j < p.L) (f : Mac.Field) (valid : globalInput f) :
    Runs p h m [f.access p.L (p.addr k j) (p.row k j)] m := by
  have ring := ok.ring
  have src := ok.source _ hk
  have ar := data.ring
  have ax := data.src _ hk
  have len : p.L ≤ 7 := by rcases ok.shape with t|t <;> omega
  have advance (d : Nat) (hd : d ≤ 512) : (p.addr k j).advance d = p.ring+d*j :=
    baseShift (j := j) ring (by omega) hd
  unfold Helper.bytes Switch.bytes B at src
  unfold B at ring
  have good := helper_good ok hk hj
  have small : p.q j < B := by have := ok.modulus _ hj; unfold B; omega
  have root (z : Nat) (hz : z ≤ 32) :
      p.ring ≤ p.rootAt j z ∧ p.rootAt j z + 16 ≤ p.ring + 16000 ∧
      p.rootAt j z % 8 = 0 := by
    unfold Lane.rootAt
    split <;> omega
  cases f with
  | digit | acc => contradiction
  | q =>
    simp only [Mac.Field.access,Mac.Field.base,Mac.Field.off,Mac.Addr.atBase,advance 8 (by decide)]
    rw [show ExpLUT.address (p.ring+8*j) 0 = p.ring+8*j by simp [ExpLUT.address,ofInt]; omega]
    exact helper_mod ok data st hj
  | recip =>
    have off : reciprocal p.L ≤ 15568 ∧ reciprocal p.L%8 = 0 := by unfold reciprocal; split <;> decide
    simp only [Mac.Field.access,Mac.Field.base,Mac.Addr.atBase,advance 8 (by decide)]
    rw [show ExpLUT.address (p.ring+8*j) (Mac.Field.off p.L .recip) = p.ring+8*j+reciprocal p.L by
      simp [ExpLUT.address,Mac.Field.off,reciprocal,ofInt]; split <;> omega]
    exact fetch ok st (by omega) (.inl data.ringApart) (by omega) (by omega)
      (Nat.div_lt_self (by decide : 0 < B) (by have := ok.modulus j hj; omega : 1 < p.q j)) (data.inverse _ hj)
  | residue =>
    have off : residue p.L ≤ 15568 ∧ residue p.L%8 = 0 := by unfold residue; split <;> decide
    simp only [Mac.Field.access,Mac.Field.base,Mac.Addr.atBase,advance 8 (by decide)]
    rw [show ExpLUT.address (p.ring+8*j) (Mac.Field.off p.L .residue) = p.ring+8*j+residue p.L by
      simp [ExpLUT.address,Mac.Field.off,residue,ofInt]; split <;> omega]
    exact fetch ok st (by omega) (.inl data.ringApart) (by omega) (by omega)
      (Nat.lt_trans (Nat.mod_lt _ (by have := ok.modulus j hj; omega : 0 < p.q j)) small) (data.rem _ hj)
  | src i =>
    have hi : i < 16 := of_decide_eq_true valid
    have eq : ExpLUT.address (p.addr k j).src (8*i) = p.origin k+128*j+8*i := by
      simp [Lane.addr,ExpLUT.address,ofInt]; omega
    simp only [Mac.Field.access,Mac.Field.base,Mac.Field.off,Mac.Addr.atBase,eq]
    exact fetch ok st (by omega) (.inl (data.srcApart _ hk)) (by omega) (by omega)
      (Nat.lt_trans (ok.helper _ hk _ hj _ hi) small) (data.input _ hk _ hj _ hi)
  | weight z =>
    have hz : z ≤ 32 := of_decide_eq_true valid
    obtain ⟨lo,hi,aligned⟩ := root z hz
    have eq : ExpLUT.address ((p.addr k j).atBase (Mac.Field.base (.weight z))) (Mac.Field.off p.L (.weight z)) =
        p.rootAt j z := by
      by_cases eq : z = 32 <;>
        simp [Mac.Field.base,Mac.Field.off,Switch.Input.off,Lane.rootAt,Mac.Addr.atBase,ExpLUT.address,
          advance 512 (by decide),advance 16 (by decide),eq,ofInt] <;> omega
    rw [Mac.Field.access,eq]
    exact fetch ok st (by omega) (.inl data.ringApart) (by omega) (by omega)
      (Nat.lt_trans ((switch_bounds good.1).1 z).1 small) (data.root _ hj z hz)
  | pre z =>
    have hz : z ≤ 32 := of_decide_eq_true valid
    obtain ⟨lo,hi,aligned⟩ := root z hz
    have eq : ExpLUT.address ((p.addr k j).atBase (Mac.Field.base (.pre z))) (Mac.Field.off p.L (.pre z)) =
        p.rootAt j z+8 := by
      by_cases eq : z = 32 <;>
        simp [Mac.Field.base,Mac.Field.off,Switch.Input.off,Lane.rootAt,Mac.Addr.atBase,ExpLUT.address,
          advance 512 (by decide),advance 16 (by decide),eq,ofInt] <;> omega
    rw [Mac.Field.access,eq]
    exact fetch ok st (by omega) (.inl data.ringApart) (by omega) (by omega)
      (((switch_bounds good.1).1 z).2) (data.shoup _ hj z hz)

#print axioms helper_mod
#print axioms helper_mat
#print axioms helper_prior
#print axioms helper_fetch
end ExpLUT
