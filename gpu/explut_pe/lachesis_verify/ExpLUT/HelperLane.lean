import ExpLUT.HelperCode

/-! The entire helper lane, including the conditional in-place update. The
first dimension of the input functions is the reduction index, and the
remaining dimensions are the tower and coefficient where applicable. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Helper
open Switch (Tower unroll Gives)


structure Lane where
  L : Nat
  ring : Nat
  src : Nat
  product : Nat
  dst : Nat
  online : Bool
  count : Nat
  i : Nat
  q : Nat → Nat
  root : Nat → Nat
  scale : Nat → Nat
  x : Nat → Nat → Nat
  helper : Nat → Nat → Nat → Nat
  old : Nat → Nat → Nat

def Lane.col (p : Lane) := p.i%(6*p.L)
def Lane.off (p : Lane) := p.i-p.col
def Lane.origin (p : Lane) (k : Nat) := p.src + (p.off+k)*bytes p.L
def Lane.which (p : Lane) (k : Nat) := k%(3*p.L)
def Lane.limb (p : Lane) (k : Nat) := p.which k/3
def Lane.n (p : Lane) (k : Nat) := p.which k%3
def Lane.fromMatrix (p : Lane) (k : Nat) :=
  p.product+(k/(3*p.L)*(6*p.L)+p.col)*bytes p.L+128*p.limb k
def Lane.offset (p : Lane) := p.i*bytes p.L
def Lane.input (p : Lane) (k z : Nat) := centered (p.x k z) (p.q (p.limb k))
def Lane.bal (p : Lane) (k z : Nat) := Digit.pick (p.input k z) (p.n k)
def Lane.digit (p : Lane) (k j z : Nat) := (p.bal k z % (p.q j : Int)).toNat
def Lane.reduced (p : Lane) (k a : Nat) :=
  if a < 16*p.L then p.digit k (a/16) (a%16) else 0
def Lane.tower (p : Lane) (k j : Nat) : Tower := ⟨p.q j,p.root j,p.scale j,0,p.helper k j⟩
def Lane.operation (p : Lane) (k j : Nat) (a : Nat → Nat) : Mac.Row :=
  ⟨p.tower k j,p.digit k j,a,B / p.q j,B % p.q j⟩
def Lane.total (p : Lane) : Nat → Nat → Nat → Nat
  | 0 => fun _ _ => 0
  | k+1 => fun j => (p.operation k j (p.total k j)).out

def Lane.row (p : Lane) (k j : Nat) := p.operation k j (p.total k j)
def Lane.word (p : Lane) (k a : Nat) :=
  if a < 16*p.L then p.total k (a/16) (a%16) else 0
def Lane.output (p : Lane) (a : Nat) :=
  if a < 16*p.L ∧ p.online then
    (p.total (6*p.L) (a/16) (a%16) + p.old (a/16) (a%16)) % p.q (a/16)
  else p.word (6*p.L) a

structure Lane.Ready (p : Lane) : Prop where
  shape : p.L = 4 ∨ p.L = 7
  size : p.count ≤ 12*p.L
  active : p.i < p.count
  ring : p.ring + 16000 ≤ B
  source : ∀ k < 6*p.L, p.origin k + bytes p.L ≤ B
  mat : ∀ k < 6*p.L, p.fromMatrix k + 128 ≤ B
  dst : p.dst+p.offset+bytes p.L ≤ B
  modulus : ∀ j < p.L, 512 < p.q j ∧ p.q j < 2^31
  norm : ∀ j < p.L, p.scale j < p.q j
  canonical : ∀ k < 6*p.L, ∀ z < 16, p.x k z < p.q (p.limb k)
  helper : ∀ k < 6*p.L, ∀ j < p.L, ∀ z < 16, p.helper k j z < p.q j
  old : p.online → ∀ j < p.L, ∀ z < 16, p.old j z < p.q j

def Lane.addr (p : Lane) (k j : Nat) : Mac.Addr :=
  ⟨p.origin k+128*j,depot+2*bytes p.L+128*j,depot+128*j,j,p.ring,
    depot+bytes p.L,128*j⟩

def Lane.args (p : Lane) := [
  Access.read (.sp .param) 4 524288 p.count,
  .read (.sp .param) 8 262160 p.product,
  .read (.sp .param) 8 262152 p.src,
  .read (.sp .param) 8 262144 p.ring]
def Lane.zero (p : Lane) (i : Nat) := [Access.localPair 4 (depot+bytes p.L+8*i) 0 0]
def Lane.mod (p : Lane) (j : Nat) := Access.read (.sp .global) 8 (p.ring+8*j) (p.q j)
def Lane.sourceAt (p : Lane) (k z : Nat) := Access.read (.sp .global) 8 (p.fromMatrix k+8*z) (p.x k z)
def Lane.moduli (p : Lane) (k z : Nat) :=
  if p.bal k z < 0 then (List.range p.L).map p.mod else []
def Lane.coeffAt (p : Lane) (k z : Nat) := p.sourceAt k z :: p.moduli k z
def Lane.storeDigit (p : Lane) (k a : Nat) :=
  [Access.localWord (depot+2*bytes p.L+8*a) (p.reduced k a)]
def Lane.round (p : Lane) (k j : Nat) := Mac.trace p.L (p.addr k j) (p.row k j)
def Lane.reloadAt (p : Lane) (k i : Nat) :=
  [Access.read (.sp .local) 8 (depot+8*perm p.L i) (p.word (k+1) (perm p.L i))]
def Lane.copyAt (p : Lane) (k i : Nat) :=
  [Access.localWord (depot+bytes p.L+8*i) (p.word (k+1) i)]
def Lane.iter (p : Lane) (k : Nat) :=
  [p.mod (p.limb k)] ++ unroll (p.coeffAt k) 0 16 ++ unroll (p.storeDigit k) 0 (words p.L) ++
  unroll Switch.clearAt 0 (words p.L) ++ unroll (p.round k) 0 p.L ++
  unroll (p.reloadAt k) 0 (words p.L) ++ unroll (p.copyAt k) 0 (words p.L)
def Lane.readOld (p : Lane) (j z : Nat) := Access.read (.sp .global) 8
  (p.dst+p.offset+8*(16*j+z)) (p.old j z)
def Lane.update (p : Lane) (j z : Nat) :=
  (if j = 0 ∧ z = 0 then [p.mod j] else []) ++ [p.readOld j z] ++
  (if j ≠ 0 ∧ z = 0 then [p.mod j] else [])
def Lane.extra (p : Lane) :=
  if p.online then unroll (fun j => unroll (p.update j) 0 16) 0 p.L else []
def Lane.storeAt (p : Lane) (i : Nat) := [Access.write (p.dst+p.offset+8*i) (p.output i)]
def Lane.final (p : Lane) := Access.read (.sp .param) 8 262168 p.dst ::
  (p.extra ++ unroll p.storeAt 0 (words p.L))
def Lane.trace (p : Lane) := p.args ++ unroll p.zero 0 (words p.L) ++
  unroll p.iter 0 (6*p.L) ++ p.final

end Helper
open Helper

theorem helper_sizes {p : Lane} (ok : p.Ready) {k} (hk : k < 6*p.L) :
    p.i < 84 ∧ p.col < 6*p.L ∧ p.limb k < p.L ∧ p.n k < 3 ∧ k < 42 := by
  have := ok.active
  have := ok.size
  unfold Lane.col Lane.limb Lane.n Lane.which
  rcases ok.shape with h|h <;> rw [h] <;> omega

theorem helper_small {p : Lane} (ok : p.Ready) {k z} (hk : k < 6*p.L) (hz : z < 16) :
    Digit.InRange (p.input k z) := by
  have q := ok.modulus (p.limb k) (helper_sizes ok hk).2.2.1
  have x := ok.canonical k hk z hz
  simp only [Lane.input,centered,Digit.InRange]
  split <;> omega

theorem helper_total {p : Lane} (ok : p.Ready) (k : Nat) {j} (hj : j < p.L) (i : Nat) :
    p.total k j i < p.q j := by
  have q := ok.modulus _ hj
  cases k
  · change 0 < p.q j; omega
  · exact Nat.mod_lt _ (show 0 < p.q j by omega)

theorem helper_good {p : Lane} (ok : p.Ready) {k j} (hk : k < 6*p.L) (hj : j < p.L) :
    (p.row k j).Good := by
  have q := ok.modulus _ hj
  have pos : 0 < p.q j := by omega
  have less : 2*p.q j < B := by unfold B; omega
  refine ⟨⟨pos,less,ok.norm _ hj,by change 0 < 32; decide,ok.helper _ hk _ hj⟩,?_,
    (fun i _ => helper_total ok k hj i),q.2,?_,Nat.mod_lt _ pos,?_⟩
  · intro i _
    change (p.bal k i % (p.q j : Int)).toNat < p.q j
    have := Int.emod_lt_of_pos (p.bal k i) (show (0 : Int) < p.q j by omega)
    omega
  · exact Nat.div_lt_self (by decide : 0 < B) (by omega : 1 < p.q j)
  · exact Nat.div_add_mod' B (p.q j)

#print axioms helper_sizes
#print axioms helper_small
#print axioms helper_total
#print axioms helper_good
end ExpLUT
