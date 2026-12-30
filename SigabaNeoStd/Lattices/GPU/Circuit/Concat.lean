import SigabaNeoStd.Lattices.GPU.Run.Concat.Execution
import SigabaNeoStd.Lattices.GPU.Circuit.Raw

/-! Row, column and block-diagonal concatenation consist entirely of
public wiring and zero constants. One proof handles both actual CUDA
word sizes. The column order is limb, row, column, coefficient. -/
namespace SigabaNeo.Lattices.GPU.Concat
open Fixed Hardware PtxSym
open Fixed.Unsigned (Word Context)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

open Raw

variable (p : Param)

abbrev inWidth (b : Bool) := Raw.width p.hw _ (p.count_pos b)
abbrev outWidth := Raw.width p.hw _ p.total_pos

def data (a : BitVec (inWidth p false).n) (b : BitVec (inWidth p true).n) : Data
  | false => unpack p.width a
  | true => unpack p.width b

def wires {C : Context} (a : Word C (inWidth p false).n) (b : Word C (inWidth p true).n) :
    Bool → ℕ → Word C (8*p.width)
  | false, i => a.slice (8*p.width*i) (8*p.width)
  | true, i => b.slice (8*p.width*i) (8*p.width)

def plan {C : Context} (a : Word C (inWidth p false).n) (b : Word C (inWidth p true).n) :
    Word C (outWidth p).n :=
  Word.collectBlocks (p.get (Word.constant _ 0) (wires p a b)) p.total

theorem plan_bits {C : Context} (a : Word C (inWidth p false).n) (b : Word C (inWidth p true).n)
    (x : C.Input) :
    pack p.width p.total (p.get 0 (data p (a.bits x) (b.bits x))) = (plan p a b).bits x := by
  apply Unsigned.block_ext
  intro i hi
  rw [pack,Unsigned.blockAt_pack _ i hi,plan]
  refine Eq.trans ?_ (Word.blockAt_collect (w := 8*p.width)
    (p.get (Word.constant _ 0) (wires p a b)) x i hi).symm
  simp only [Param.get]
  cases p.owner (p.dst.decode p.degree i) with
  | none => exact (Word.bits_constant x _ 0).symm
  | some s =>
    cases s <;> simp only [wires,data,Word.bits_slice,unpack_bits p.hw] <;> rfl

def concat := Unsigned.twoInputs ⟨"Concat",by decide⟩ (outWidth p)
  (plan p (Unsigned.left _ _) (Unsigned.right _ _))

abbrev In (p : Param) : List Ty := [.uint (inWidth p false), .uint (inWidth p true)]

def dataOf (x : Env (In p)) : Data :=
  data p (x.get .here).data (x.get (.prev .here)).data

def concatGPU : Kernel 2 (In p) [.uint (outWidth p)] where
  image := copyBatchArt
  call x := p.call (dataOf p x)
  coinBytes := 0
  run x _ := .cons ⟨pack p.width p.total (p.get 0 (dataOf p x))⟩ .nil
  encode := Raw.reply p.hw p.total_pos
  faithful := Raw.faithful p.hw p.total_pos

def Fits : Prop := p.width*p.count false + p.width*p.count true +
    p.width*p.total + 68*1024*1024 + 72 < 2^47

theorem concat_correct (fits : Fits p) :
    (concatGPU p).NativeCorrect (concat p) p.bind := by
  refine ⟨⟨copyBatch_kernel,copyBatch_ptx_decoded,fun x => ⟨?_,?_⟩⟩,rfl,?_⟩
  · change (p.call (dataOf p x)).Fits 0
    simp [Param.call,Native.call,Param.inputs,Param.sizes,Call.Fits,
      Fin.sum_univ_two,Raw.length p.hw]
    unfold Fits at fits
    omega
  · intro b hb
    rw [empty_of_size hb]
    change p.bind.Executes (p.call (dataOf p x)) _ _
      (Reply.single 0 (encode p.width p.total (pack p.width p.total (p.get 0 (dataOf p x)))))
    rw [encode_pack p.hw]
    exact terminates p (dataOf p x)
  · intro x r
    exact congrArg (fun z => Bundle.cons (Val.mk (t := .uint (outWidth p)) z) .nil)
      (plan_bits p (Unsigned.left _ _) (Unsigned.right _ _)
        ((x.get .here).data,(x.get (.prev .here)).data))

end SigabaNeo.Lattices.GPU.Concat
