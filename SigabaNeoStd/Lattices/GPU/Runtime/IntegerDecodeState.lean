import SigabaNeoStd.Lattices.GPU.Runtime.IntegerWindow
import SigabaNeoStd.Lattices.GPU.Runtime.IntegerLoop
import SigabaNeoStd.Lattices.GPU.Runtime.LongDivision

namespace SigabaNeo.Lattices.GPU.Runtime.Integers
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout v.arity 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r : ℕ}

open LongWord

/-! Decode the mixed-radix expansion with a multiword plaintext modulus.
The quotient remains strictly below the modulus. A bit tracks rounding
ties and the intermediate multiplication may produce one extra word. -/

namespace Input
variable (v : Input) (i k : ℕ)
def quot := (v.stream i).quotient v.plaintext k
def half := (v.stream i).half v.plaintext k
def numerator := (v.stream i).numerator v.plaintext k
def remainder := (v.stream i).remainder v.plaintext k
def overflow (j : ℕ) := transfer (v.digit i k) v.plaintext (v.quot i k) 0 j
def remAt (j : ℕ) := LongWord.rest (v.q k) (v.numerator i k) j

variable (L : PtxHeapLayout v.arity 1)
def decodeRegs : Bindings := [(552,v.ptr L i),(553,v.boolean.toNat)] ++ v.frame L i
def scaledRegs : Bindings := [(550,(v.half i k).toNat),(554,k)] ++ v.decodeRegs i L
def rounding := point 933 ((550,(v.half i v.s.limbs).toNat)::v.decodeRegs i L)
def decoding :=
  if k < v.s.limbs then point 687 (v.scaledRegs i k L) else v.rounding i L
def multiplied := point 729 ((559,v.overflow i k v.words)::(570,0)::v.scaledRegs i k L)
def multiplying (j : ℕ) :=
  if j < v.words then point 692 ([(555,j),(559,v.overflow i k j),(558,plus L.scratchAddr
    (scaled (plus k (low i v.s.limbs)) 3))] ++ v.scaledRegs i k L)
  else v.multiplied i k L
def divRegs : Bindings :=
  (590,Mixed.slot L.paramsAddr v.origin k)::v.scaledRegs i k L
def divided := point 835 ([(596,v.remainder i k),(570,0)] ++ v.divRegs i k L)
def dividing (j : ℕ) :=
  if j = 0 then v.divided i k L
  else point 734 ([(591,j),(559,v.remAt i k j),(570,0)] ++ v.divRegs i k L)
def atWord (j : ℕ) :=
  [(595,plus (L.outAddrs 0) (scaled (plus (j+1) (v.out i)) 3)),(591,j+1)] ++ v.divRegs i k L
def division (j : ℕ) :=
  point 743 ([(600,v.q k%B),(597,(v.src k).index),(596,part (v.numerator i k) j),
    (559,v.remAt i k (j+1)),(570,0)] ++ v.atWord i k L j)
def quotient (j : ℕ) :=
  point 829 ([(559,part (v.quot i (k+1)) j),(596,v.remAt i k j)] ++ v.atWord i k L j)
end Input

theorem multiplier_at (yes : v.decode = true) (hj : j < v.words) :
    v.args[7+v.s.limbs*3+j]? = some (part v.plaintext j) := by
  have len : (v.header ++ Mixed.table v.src v.s.limbs).length = 7+v.s.limbs*3 := by
    simp [Input.header,Mixed.table];omega
  rw [Input.args,List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left,
    Input.multiplier,ite_eq_left yes,List.getElem?_ofFn,dite_eq_left hj]

theorem multiplier_addr (v : Input) (p j : ℕ) :
    offset (plus p (scaled (plus j v.factorPtr) 3)) 0 =
    offset p (8*(9+3*v.s.limbs+(7+v.s.limbs*3+j))) := by
  simp only [Input.factorPtr,Input.origin,offset_eq,low_eq,plus_eq,
    scaled_eq (by decide : 3 ≤ 64),base,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  congr 1;ring

theorem multiplier (d : Device v.call P L code) (t : v.call.Id)
    (yes : v.decode = true) (hj : j < v.words) (r : Accesses P.init M R) :
    Load (P.env t) R M (.sp .global) 8
      (offset (plus L.paramsAddr (scaled (plus j v.factorPtr) 3)) 0) (part v.plaintext j) := by
  have args : v.call.params = v.s.params v.args := rfl
  exact move ((Regs.source (d.io t) r).arg args (multiplier_at yes hj) (fits ..))
    (multiplier_addr ..)

theorem advance (h : Valid v) (i : ℕ) (hk : k < v.s.limbs) :
    v.quot i (k+1) = v.numerator i k/v.q k :=
  ((h.stream i).take hk.le).advance _

theorem carry_top (h : Valid v) (i : ℕ) (yes : v.decode = true)
    (hk : k < v.s.limbs) :
    v.overflow i k v.words = v.remAt i k v.words := by
  obtain ⟨pos,lim⟩ := h.target yes
  have old : v.quot i k < v.plaintext := ((h.stream i).take hk.le).lower pos
  have new : v.quot i (k+1) < v.plaintext := ((h.stream i).take hk).lower pos
  rw [advance h i hk] at new
  have bound := (Nat.div_lt_iff_lt_mul (h.q hk).1).mp (new.trans lim)
  have fit : v.numerator i k/B^v.words < v.q k :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [mul_comm])
  rw [Input.overflow,LongWord.overflow lim (old.trans lim),add_zero,Input.remAt,LongWord.rest,
    Nat.mod_eq_of_lt fit]
  rfl

theorem decodeStart (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (yes : v.decode = true) (r : Accesses P.init M R) :
    Through P t R W M (v.converted L i) M (v.decoding i 0 L) := by
  have u := Regs.source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have mode := u.byOffset (j:=3) args rfl (bool_lt v.decode)
  have boolean := u.byOffset (j:=4) args rfl (bool_lt v.boolean)
  have take := congrArg some ((BitOps.flag v.decode).trans (decide_eq_false (by simp [yes])))
  have start : 0 = (v.half i 0).toNat :=
    congrArg Bool.toNat ((v.stream i).initial v.plaintext).2.symm
  have ptr := congrArg (fun x => some (plus (L.outAddrs 0) (scaled x 3))) (outStart h hi)
  rw [Input.decoding,ite_eq_left h.shape.limbs]
  refine through (path:=.block 3 [.load v.decode.toNat] (.branch false
    (.block 4 [.load v.boolean.toNat] (.branch false (.branch false (.block 2 []
    .stop)))))) (d.code t) ?_
  exact path%[mode,2,take,3,boolean,rfl,rfl,2,rfl,rfl,congrArg some start,rfl,ptr,kept% 28]


end SigabaNeo.Lattices.GPU.Runtime.Integers
