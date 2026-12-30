import SigabaNeoStd.Lattices.GPU.Decode.Project64
import SigabaNeoStd.Lattices.GPU.Run.Project.U64.Output
import SigabaNeoStd.Lattices.GPU.Run.Project.U32.Output
import SigabaNeoStd.Lattices.GPU.Circuit.Raw
import SigabaNeoStd.Circuit.Unsigned.Division

/-! The coefficient-only, unscaled projection. The hardware computes
reciprocal products and conditional subtraction. The reference circuit
computes division with remainder for the selected public moduli. -/
namespace SigabaNeo.Lattices.GPU.Project
open Fixed Hardware Hardware.PTX PtxSym Raw
open Fixed.Unsigned (Word Context U64)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable (p : Param) {w : ℕ} (hw : w = 4 ∨ w = 8)

abbrev inWidth := Raw.width hw p.inputsN p.in_pos
abbrev outWidth := Raw.width hw p.outputsN p.out_pos

def reduceWire {C : Context} (a : Word C (inWidth p hw).n) (i : ℕ) : U64 C :=
  let j := p.keep (i / p.count)
  (widen w a (j*p.count + i%p.count)).remainder (p.q j)

def plan {C : Context} (a : Word C (inWidth p hw).n) : Word C (outWidth p hw).n :=
  Word.collectBlocks (fun i => (reduceWire p hw a i).slice 0 (8*w)) p.outputsN

theorem plan_bits {C : Context} (a : Word C (inWidth p hw).n) (x : C.Input) :
    pack w p.outputsN (p.project w (unpack w (a.bits x))) = (plan p hw a).bits x := by
  apply Unsigned.block_ext
  intro i hi
  have hj := p.retained _ (Raw.split_lt (n := p.target) (d := p.count) hi)
  have h : (reduceWire p hw a i).value x = p.project w (unpack w (a.bits x)) i := by
    rw [reduceWire,Word.value_remainder _ _ _ (p.pos _ hj),value_widen,Param.project,Param.value,
      truncate_unpack hw]
  rw [pack,Unsigned.blockAt_pack _ _ hi,← h,plan]
  refine Eq.trans ?_ (Word.blockAt_collect (w := 8*w)
    (fun i => (reduceWire p hw a i).slice 0 (8*w)) x i hi).symm
  rw [Word.bits_slice]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
  rfl

def modulusReduce := Unsigned.oneInput ⟨"ModulusReduce",by decide⟩ (outWidth p hw)
  (plan p hw (Unsigned.input _))

def dataOf (x : Env [.uint (inWidth p hw)]) : Data :=
  unpack w (x.get .here).data

def implementation (a : Artifact) : Kernel 2 [.uint (inWidth p hw)] [.uint (outWidth p hw)] where
  image := a
  call x := p.call w (dataOf p hw x)
  coinBytes := 0
  run x _ := .cons ⟨pack w p.outputsN (p.project w (dataOf p hw x))⟩ .nil
  encode := Raw.reply hw p.out_pos
  faithful := Raw.faithful hw p.out_pos

include hw in
theorem fits (f : Data) : (p.call w f).Fits 0 := by
  have inBound := p.in_size
  have outBound := p.out_size
  simp [Param.call,Native.call,Param.inputs,Param.sizes,Call.Fits,
    Fin.sum_univ_two,Raw.length hw,ofWords_size]
  rcases hw with rfl|rfl <;> omega

theorem correct {a : Artifact} {d : Lachesis.Front.KDecoded}
    (read : decodeEntry a = some d)
    (run : ∀ f, (p.bind w).Executes (p.call w f) d ByteArray.empty (Reply.single 0 (p.output w f))) :
    (implementation p hw a).NativeCorrect (modulusReduce p hw) (p.bind w) := by
  refine ⟨⟨d,read,fun x => ⟨fits p hw (dataOf p hw x),?_⟩⟩,rfl,?_⟩
  · intro b hb
    rw [empty_of_size hb]
    change (p.bind w).Executes (p.call w (dataOf p hw x)) _ _
      (Reply.single 0 (encode w p.outputsN (pack w p.outputsN (p.project w (dataOf p hw x)))))
    rw [encode_pack hw]
    exact run _
  · intro x r
    exact congrArg (fun z => Bundle.cons (Val.mk (t := .uint (outWidth p hw)) z) .nil)
      (plan_bits p hw (Unsigned.input _) (x.get .here).data)

/-- The native launcher selects the narrow specialization only if every
source modulus fits. Both templates use the same descriptor layout. -/
def wordBytes := if ∀ j : Fin p.source, (p.q j.val).toNat < 2^32 then 4 else 8

theorem wordBytes_ok : wordBytes p = 4 ∨ wordBytes p = 8 := by
  unfold wordBytes
  split <;> simp

theorem wordBytes_fits : p.Fits (wordBytes p) := by
  unfold wordBytes
  split
  · next h => exact fun j hj => h ⟨j,hj⟩
  · exact fun j _ => (p.q j).toNat_lt

def modulusReduceAtGPU := implementation p hw (if w = 4 then project32Art else project64Art)

theorem modulusReduceAt_correct (h : p.Fits w) :
    (modulusReduceAtGPU p hw).NativeCorrect (modulusReduce p hw) (p.bind w) := by
  rcases hw with rfl|rfl
  · exact correct p _ project32_ptx_decoded (U32.runs h)
  · exact correct p _ project64_ptx_decoded U64.runs

abbrev modulusReduceGPU := modulusReduceAtGPU p (wordBytes_ok p)

theorem modulusReduce_correct :
    (modulusReduceGPU p).NativeCorrect (modulusReduce p (wordBytes_ok p)) (p.bind (wordBytes p)) :=
  modulusReduceAt_correct p _ (wordBytes_fits p)

end SigabaNeo.Lattices.GPU.Project
