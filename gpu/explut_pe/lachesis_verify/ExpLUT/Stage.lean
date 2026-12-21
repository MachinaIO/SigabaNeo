import ExpLUT.LaneDecode
import ExpLUT.Aut
import ExpLUT.Decompress

namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def stageMulBody : Code := lane% "stage_mul"
def stageDifBody : Code := lane% "stage_dif"
def stageDitBody : Code := lane% "stage_dit"
def stageDcBody : Code := lane% "stage_dc"
def stageAutBody : Code := lane% "stage_aut"

/-- Exactly one CTA. The decoder gives threadIdx.x register zero.
    A lane supplies its reads from the pre-stage arrays. -/
def LaneRefines (body : Code) (i : Nat) (tr : List Access) : Prop :=
  ∀ e : E, e.code = body → e.entry = 0 → e.initial 0 = some i →
    (∀ a ∈ tr, Access.backed e a) → Progress e e.start tr

def laneAddr (p i : Nat) := address (add p (AluOp.apply (.mulWide 32 false) [i,8])) 0

theorem laneAddr_eq {p i : Nat} (hi : i < 2^32) (hp : p+8*i < B) :
    laneAddr p i = p+8*i := by
  have h : AluOp.apply (.mulWide 32 false) [i,8] = i*8 := by
    simp only [AluOp.apply, product, Bool.false_eq_true, ite_false, Nat.mod_eq_of_lt hi, ofInt]
    norm_cast
    exact Nat.mod_eq_of_lt (by omega)
  rw [laneAddr,h]
  unfold B at hp
  simp only [address, add, AluOp.apply, ofInt]
  omega

theorem lane_separate {p i j : Nat} (h : i < j) (hj : j < 2^32) (hp : p+8*j < B) :
    laneAddr p i + 8 ≤ laneAddr p j := by
  rw [laneAddr_eq (by omega) (by omega),laneAddr_eq hj hp]
  omega

def laneRead (p i x : Nat) : Access := .read (.sp .global) 8 (laneAddr p i) x
def laneWrite (p i x : Nat) : Access := .write (laneAddr p i) (x%B)

local macro "restOfLane" : tactic => `(tactic|
  repeat first
    | exact Cert.stop rfl
    | refine Cert.load rfl ?_
    | refine Cert.alu _ rfl rfl rfl ?_
    | refine Cert.store _ rfl rfl ?_)

local macro "replayLane " idx:term : tactic => `(tactic| (
  intro e hb he hi ok
  refine prefixCert ?_ hb he ok
  restOfLane
  refine Cert.alu [$idx] ?_ rfl rfl ?_
  · simp [Env.start, TState.set, TState.adv, TState.val, hi]
  restOfLane))

/-- Twist or precomputed pointwise multiplication, one factor per lane. -/
theorem stage_mul (a b c i x w q : Nat) (hx : x < q) (hw : w < q) (hq : 2*q < B) :
    LaneRefines stageMulBody i (params [a,b,c,q] ++
      [laneRead a i x,laneRead b i w,laneRead c i (w*B/q),laneWrite a i (x*w%q)]) := by
  rw [← shoup_eq hx hw hq]
  replayLane i

def butterflyTrace (a b c d i x y w q u v : Nat) :=
  params [a,b,c,d,q] ++ [laneRead a i x,laneRead b i y,laneRead c i w,
    laneRead d i (w*B/q),laneWrite a i u,laneWrite b i v]

theorem stage_dif (a b c d i x y w q : Nat)
    (hx : x < q) (hy : y < q) (hw : w < q) (hq : 2*q < B) :
    LaneRefines stageDifBody i (butterflyTrace a b c d i x y w q
      ((x+y)%q) (((x+q-y)%q)*w%q)) := by
  rw [← sum_eq hx hy hq, ← shoup_eq (Nat.mod_lt (x+q-y) (by omega : 0 < q)) hw hq,
    ← diff_eq hx hy hq]
  replayLane i

theorem stage_dit (a b c d i x y w q : Nat)
    (hx : x < q) (hy : y < q) (hw : w < q) (hq : 2*q < B) :
    LaneRefines stageDitBody i (butterflyTrace a b c d i x y w q
      ((x+y*w%q)%q) ((x+q-y*w%q)%q)) := by
  have hm := Nat.mod_lt (y*w) (by omega : 0 < q)
  rw [← sum_eq hx hm hq, ← diff_eq hx hm hq, ← shoup_eq hy hw hq]
  replayLane i

theorem stage_dc (a b i x r d q w : Nat) (z : Int)
    (hx : x < q) (hq : 2*q < B) (hd : Odd d) (hb : d < B)
    (hxz : (x : Int) ≡ z [ZMOD (q : Int)]) (hr : (r : Int) = z % d)
    (hw : w < q) (hinv : d*w ≡ 1 [MOD q]) :
    LaneRefines stageDcBody i (params [a,b,d,q,w,w*B/q] ++
      [laneRead a i x,laneRead b i r,laneWrite a i (nearest d z % q).toNat]) := by
  rw [← dc_eq x r d q w z hx hq hd hb hxz hr hw hinv]
  have hq' : q % B ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  replayLane i
  refine Cert.alu [r,q] rfl rfl (by simp [AluOp.unspec, B] at *; assumption) ?_
  refine Cert.alu [d,q] rfl rfl (by simp [AluOp.unspec, B] at *; assumption) ?_
  restOfLane

theorem stage_aut (p a i k bits v : Nat) (hi : i < 2^32) (he : bits ≤ 31)
    (hk : k < 2*2^bits) :
    LaneRefines stageAutBody i (params [p,a,k] ++ [.read (.sp .param) 4 (2^18*4) bits,
      .read (.sp .global) 8 (atSlot a (sourceSlot i (2^bits) k)) v,laneWrite p i v]) := by
  have h : AluOp.apply (.cvt 64 32 false) [i] = i := by
    change i%2^32%2^64 = i
    omega
  rw [← slot_eq i k bits he hk]
  conv => rhs; arg 2; arg 2; arg 1; arg 3; arg 2; arg 1; rw [← h]
  replayLane i

#print axioms laneAddr_eq
#print axioms lane_separate
#print axioms stage_mul
#print axioms stage_dif
#print axioms stage_dit
#print axioms stage_dc
#print axioms stage_aut
end ExpLUT
