import SigabaNeoStd.Circuit.Unsigned.Division
import SigabaNeoStd.Circuit.Unsigned.Results
import SigabaNeoStd.Lattices.GPU.Circuit.Dwords
import PE.ExpLUT.GPU.Run.Execution

namespace AdvancedCryptography.ExpLUT.GPU
open SigabaNeo SigabaNeo.Lattices SigabaNeo.Lattices.GPU
open Fixed Hardware PtxSym
open Fixed.Unsigned (Word U64 Context)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! The input ports contain 256 unsigned 16-bit digits. The two result
ports use the same uint32_t plane layout as explut_digit_mul. -/

def digitWidth : Width := ⟨16*256,by decide⟩
def resultWidth := width32 256 (by decide)
abbrev ports := [Ty.uint digitWidth,Ty.uint digitWidth]
abbrev outPorts := [Ty.uint resultWidth,Ty.uint resultWidth]
abbrev ctx := Unsigned.binary digitWidth digitWidth

def digits (x : BitVec digitWidth.n) (i : ℕ) : UInt16 :=
  ⟨Unsigned.blockAt 16 x i⟩

def a (e : Env ports) : Plane := digits (e.get .here).data
def b (e : Env ports) : Plane := digits (e.get (.prev .here)).data

def readDigit (w : Word ctx digitWidth.n) (i : ℕ) : U64 ctx :=
  (w.slice (16*i) 16).slice 0 64

theorem readDigit_eval (w : Word ctx digitWidth.n) (i : ℕ) (x : ctx.Input) :
    (readDigit w i).value x = widen (digits (w.bits x) i) := by
  apply UInt64.toNat_inj.mp
  change ((readDigit w i).bits x).toNat = _
  rw [readDigit,Word.bits_slice,Word.bits_slice,BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
  rfl

def gates (p i : ℕ) : U64 ctx :=
  ((readDigit (Unsigned.left digitWidth digitWidth) i).mul
    (readDigit (Unsigned.right digitWidth digitWidth) i)).remainder (UInt64.ofNat p)

theorem gates_eval (p : ℕ) (hp : 0 < p) (hs : p < 2^32) (i : ℕ) (x : ctx.Input) :
    (gates p i).value x = plane (digits x.1) (digits x.2) p i := by
  have hm : 0 < (UInt64.ofNat p).toNat := by rw [toNat_ofNat_lt (by omega)];exact hp
  rw [gates,Word.value_remainder _ _ _ hm,Word.value_mul,readDigit_eval,readDigit_eval]
  change widen (digits x.1 i) * widen (digits x.2 i) % UInt64.ofNat p = _
  have h := bound (digits x.1 i) (digits x.2 i)
  unfold product at h
  rw [widen,widen,← UInt64.ofNat_mul,← UInt64.ofNat_mod (by omega) (by omega)]
  rfl

def digitMul : Subcircuit ports outPorts :=
  Unsigned.twoResults ⟨"DigitMul",by decide⟩ resultWidth resultWidth
    (collect32 (gates 65537) 256) (collect32 (gates 786433) 256)

def call (x y : Plane) : Call 2 2 := ⟨config,[],inputs x y,sizes,0⟩
theorem fits (x y : Plane) : (call x y).Fits 0 := by
  simp [Call.Fits,call,inputs,sizes,Fin.sum_univ_succ]

def value (x y : Plane) : Env outPorts :=
  .cons ⟨packed32 256 (plane x y 65537)⟩ (.cons ⟨packed32 256 (plane x y 786433)⟩ .nil)

def encode (e : Env outPorts) : Reply 2 :=
  ⟨0,![buffer32 (n := 256) (e.get .here).data,
       buffer32 (n := 256) (e.get (.prev .here)).data]⟩

theorem faithful : Function.Injective encode := by
  intro e f h
  match e,f with
  | .cons ⟨w⟩ (.cons ⟨v⟩ .nil), .cons ⟨x⟩ (.cons ⟨y⟩ .nil) =>
    have hx : w = x := buffer32_injective 256 (congrArg (fun r => r.views 0) h)
    have hy : v = y := buffer32_injective 256 (congrArg (fun r => r.views 1) h)
    rw [hx,hy]

theorem reply (x y : Plane) : encode (value x y) = ⟨0,outputs x y⟩ := by
  change Reply.mk 0 ![buffer32 (packed32 256 (plane x y 65537)),
    buffer32 (packed32 256 (plane x y 786433))] = _
  rw [buffer32_packed,buffer32_packed]
  rfl

def digitMulGPU : Kernel 2 ports outPorts 2 where
  image := explutDigitArt
  call e := call (a e) (b e)
  coinBytes := 0
  run e _ := value (a e) (b e)
  encode := encode
  faithful := faithful

theorem digitMul_correct : digitMulGPU.Correct digitMul .interleaved := by
  refine ⟨⟨explutDigit_prog,explutDigit_ptx_decoded,fun e => ⟨fits (a e) (b e),?_⟩⟩,rfl,?_⟩
  · intro coins _
    change (call (a e) (b e)).Executes explutDigit_prog coins
      (encode (value (a e) (b e))) .interleaved
    rw [reply]
    exact terminates _ _ _
  · intro e _
    let arg : ctx.Input := ((e.get .here).data,(e.get (.prev .here)).data)
    have he (p : ℕ) (hp : 0 < p) (hs : p < 2^32) :
        packed32 256 (plane (a e) (b e) p) = (collect32 (gates p) 256).bits arg :=
      packed32_eq (fun i _ => gates_eval p hp hs i arg)
    exact congrArg₂ (fun x y => Bundle.cons (Val.mk (t := .uint resultWidth) x)
      (.cons (Val.mk (t := .uint resultWidth) y) .nil)) (he 65537 (by decide) (by decide))
        (he 786433 (by decide) (by decide))

end AdvancedCryptography.ExpLUT.GPU
