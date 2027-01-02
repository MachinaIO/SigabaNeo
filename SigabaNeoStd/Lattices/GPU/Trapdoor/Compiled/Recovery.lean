import SigabaNeoStd.GPU.PTX.Block.Integer
import SigabaNeoStd.GPU.PTX.Block.Coordinates
import SigabaNeoStd.Lattices.GPU.Trapdoor.Parameters

/-! # Recovering a signed coefficient from the scratch CRT fields

The machine identities hold for every pair of 32-bit inputs. Canonical
residues additionally give the centered integer satisfying both congruences.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Recovery

open PtxSym.Block.Scalar.IntOp Lachesis Shape

set_option maxHeartbeats 370000
set_option maxRecDepth 4096

def centered (a : ℕ) : ℤ :=
  toInt 32 (ofInt 32 ((a:ℤ) - (if a > main/2 then (main:ℤ) else 0)))

def centerCode (a : ℕ) : ℕ :=
  let v := narrow a
  let sub := if bit (Cmp.gt.on 32 false v 1006632960) = 0 then (0:ℕ) else 2013265921
  ofInt 64 (toInt 32 (ofInt 32 ((v:ℤ)-sub)))

def reconstruct (a b : ℕ) :=
  a + main*(9*((a+aux+2^32-b)%2^32)%aux)

def recover (a b : ℕ) : ℤ :=
  let v := reconstruct a b
  if v > main*aux/2 then (v:ℤ) - ↑(main*aux) else v

/-- The multiply-high trick for division by the two constant CRT moduli. -/
def reduceCode (p factor x : ℕ) :=
  let u := AluOp.apply (.mulHi 64 false) [x,factor]
  let v := AluOp.apply (.sub 64) [x,u]
  let c := AluOp.apply (.shr 64 false) [v,1]
  let z := AluOp.apply (.add 64) [c,u]
  let q := AluOp.apply (.shr 64 false) [z,30]
  let w := AluOp.apply (.mulLo 64) [q,p]
  AluOp.apply (.sub 64) [x,w]

private theorem reduceCode_eq {x p factor : ℕ} (hx : x < 2^64)
    (hf : factor < 2^64)
    (exactDiv : let u := x*factor/2^64; ((x-u)/2+u)/2^30 = x/p) :
    reduceCode p factor x = x%p := by
  simp only [reduceCode,AluOp.apply,Bool.false_eq_true,ite_false,
    show Nat.min (1%2^32) 64=1 by decide,show Nat.min (30%2^32) 64=30 by decide]
  let u := x*factor/2^64
  have hu : u ≤ x := by
    calc
      _ ≤ x*2^64/2^64 := Nat.div_le_div_right (Nat.mul_le_mul_left x hf.le)
      _ = x := Nat.mul_div_cancel _ (by decide)
  have hi : ofInt 64 (product 64 false x factor/2^64) = u := by
    simp only [product,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt (show x < 2^64 by omega),
      Nat.mod_eq_of_lt hf]
    change ofInt 64 (↑(x*factor:ℕ) / (↑((2:ℕ)^64):ℤ)) = u
    rw [← Int.natCast_ediv,asNat,Nat.mod_eq_of_lt (show u < 2^64 by omega)]
  have d : ofInt 64 ((x:ℤ)-u) = x-u := by
    rw [← Int.natCast_sub hu,asNat,Nat.mod_eq_of_lt ((Nat.sub_le ..).trans_lt hx)]
  have approximate : ((x-u)/2+u)/2^30 = x/p := exactDiv
  simp only [hi,d,Nat.shiftRight_eq_div_pow,show (2:ℕ)^1=2 by decide]
  rw [Nat.mod_eq_of_lt (show x-u < 2^64 by omega)]
  have he : (x-u)/2+u < 2^64 := by omega
  rw [Nat.mod_eq_of_lt he,Nat.mod_eq_of_lt he,approximate]
  have le := Nat.div_mul_le_self x p
  change ofInt 64 ((x:ℤ)-↑((x/p*p)%2^64:ℕ)) = _
  rw [Nat.mod_eq_of_lt (le.trans_lt hx),← Int.natCast_sub le,← Nat.mod_eq_sub_div_mul,
    asNat,Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt hx)]

theorem reduce_main {x : ℕ} (hx : x < 2^64) :
    reduceCode main 1229782928473866755 x = x%main :=
  reduceCode_eq hx (by decide) (by dsimp only [main]; omega)

theorem reduce_aux {x : ℕ} (hx : x < 2^64) :
    reduceCode aux 3416063705287649453 x = x%aux :=
  reduceCode_eq hx (by decide) (by dsimp only [aux]; omega)

def dualCode (lo hi : ℕ) :=
  let a := AluOp.apply (.cvt 32 64 false) [lo]
  let b := AluOp.apply (.add 32) [a,1811939329]
  let d := AluOp.apply (.sub 32) [b,hi]
  let x := AluOp.apply (.mulWide 32 false) [d,9]
  let k := reduceCode aux 3416063705287649453 x
  let j := AluOp.apply (.mulLo 64) [k,2013265921]
  let r := AluOp.apply (.add 64) [j,lo]
  let t := AluOp.apply (.setp .gt 64 false) [r,1823957850997653504]
  let e := AluOp.apply (.add 64) [r,14798828371714244607]
  AluOp.apply .selp [e,r,t]

variable {a b : ℕ}

theorem centerCode_eq (ha : a < 2^32) : centerCode a = ofInt 64 (centered a) := by
  simp only [centerCode,narrow_eq ha,bit,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
    decide_eq_true_eq,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt (show (1006632960:ℕ)<2^32 by decide),
    centered,main]
  simp only [Int.ofNat_lt,show (2013265921:ℕ)/2=1006632960 by decide,gt_iff_lt]
  by_cases above : 1006632960 < a <;> simp only [above,ite_false,ite_true] <;> rfl

theorem centered_eq (ha : a < main) :
    centered a = if a > main/2 then (a:ℤ)-main else a := by
  unfold centered toInt ofInt main at *
  split_ifs <;> omega

private theorem center64 {v : ℕ} (lt : v < 2^64) :
    (if bit (Cmp.gt.on 64 false v 1823957850997653504) = 0 then v else (v+14798828371714244607)%2^64) =
      ofInt 64 (if v > main*aux/2 then (v:ℤ)-↑(main*aux) else ↑v) := by
  simp only [bit,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,decide_eq_true_eq,Int.ofNat_lt,
    Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt (show (1823957850997653504:ℕ) < 2^64 by decide),
    show main*aux/2=1823957850997653504 by decide,gt_iff_lt]
  by_cases above : 1823957850997653504 < v
  · simp only [above,ite_true,one_ne_zero,ite_false]
    rw [← asNat,Int.natCast_add,ofInt,ofInt,
      show (v:ℤ)+↑(14798828371714244607:ℕ) = (v:ℤ) - ↑(main*aux) + 2^64 by
        rw [sub_add_eq_add_sub,add_sub_assoc]; rfl,Int.add_emod_right]
  · simp only [above,ite_false,ite_true,asNat,Nat.mod_eq_of_lt lt]

private theorem combine {r : ℕ} (ha : a < 2^32) (hr : r < aux) :
    let v := (r*2013265921%2^64+a)%2^64
    (if bit (Cmp.gt.on 64 false v 1823957850997653504) = 0 then v else (v+14798828371714244607)%2^64) =
      ofInt 64 (if a+main*r > main*aux/2 then (↑(a+main*r):ℤ)-↑(main*aux) else ↑(a+main*r)) := by
  have bound := Nat.mul_le_mul_right 2013265921 hr.le
  have sm := (Nat.add_lt_add_of_le_of_lt bound ha).trans_le
    (by decide : aux*2013265921+2^32 ≤ 2^64)
  have small : r*2013265921 < 2^64 := (Nat.le_add_right _ a).trans_lt sm
  dsimp only
  rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt sm,center64 sm,Nat.add_comm _ a,Nat.mul_comm r]

theorem dualCode_eq (ha : a < 2^32) (hb : b < 2^32) :
    dualCode a b = ofInt 64 (recover a b) := by
  let d := (a+aux+2^32-b)%2^32
  have hd : d < 2^32 := Nat.mod_lt _ (by decide)
  have diff : ofInt 32 (((narrow a+1811939329)%2^32:ℕ) - (b:ℤ)) = d := by
    rw [narrow_eq ha]
    unfold ofInt d aux
    rw [Int.natCast_emod,Int.natCast_pow,Int.cast_ofNat_Int,Int.emod_sub_emod]
    have hb' : b ≤ a+1811939329+2^32 := by omega
    rw [← Int.toNat_natCast ((a+1811939329+2^32-b)%2^32), Int.natCast_emod,Int.natCast_sub hb']
    simp only [Int.natCast_add, Int.natCast_pow,Int.cast_ofNat_Int,add_sub_right_comm,Int.add_emod_right]
  have rem : reduceCode aux 3416063705287649453 (wide d 9) = 9*d%aux := by
    rw [wide_eq hd (by decide),Nat.mul_comm d,reduce_aux (by omega)]
  have small := Nat.mod_lt (9*d) (by decide : 0 < aux)
  have diff' : AluOp.apply (.sub 32)
      [AluOp.apply (.add 32) [AluOp.apply (.cvt 32 64 false) [a],1811939329],b] = d := by
    simp only [AluOp.apply,Bool.false_eq_true,ite_false]
    exact diff
  have rem' : reduceCode aux 3416063705287649453 (AluOp.apply (.mulWide 32 false) [d,9]) = 9*d%aux := rem
  simp only [dualCode,diff',rem']
  exact combine ha small

theorem reconstruct_mod (ha : a < main) (hb : b < aux) :
    reconstruct a b % main = a ∧ reconstruct a b % aux = b ∧ reconstruct a b < main*aux := by
  have e : (a+aux+2^32-b)%2^32 = a+aux-b := by unfold main aux at *; omega
  rw [reconstruct,e]
  let d := a+aux-b
  have hr := Nat.mod_lt (9*d) (by decide : 0 < aux)
  refine ⟨?_,?_,?_⟩
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  · change (a+main*(9*d%aux))%aux = b
    have eq : a+main*(9*d)+aux = b+aux*(10*d) := by unfold d main aux at *; omega
    calc
      _ = (a+main*(9*d))%aux := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,← Nat.add_mod]
      _ = (a+main*(9*d)+aux)%aux := (Nat.add_mod_right ..).symm
      _ = b := by rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
  · rw [Nat.add_comm]
    exact PtxSym.Block.Coordinates.bound ha hr

theorem recover_mod (ha : a < main) (hb : b < aux) :
    recover a b % main = a ∧ recover a b % aux = b ∧
      -(↑(main*aux/2):ℤ) ≤ recover a b ∧ recover a b ≤ ↑(main*aux/2) := by
  obtain ⟨h₁,h₂,h₃⟩ := reconstruct_mod ha hb
  simp only [recover]
  unfold main aux at *
  split <;> omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Recovery
