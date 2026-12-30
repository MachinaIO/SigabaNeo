import SigabaNeoStd.Lattices.GPU.Run.Gather.Execution
import SigabaNeoStd.Lattices.GPU.Circuit.Raw
import SigabaNeoStd.Circuit.Unsigned.Lookup

/-!
# Indexed coefficients and slices

The coefficient position is a device input, in the order scalar then
matrix. The result agrees with list indexing with default zero even
when the 64-bit position is out of range. A prefix has no position
port. It passes index zero and a view of exactly the requested length.
-/

namespace SigabaNeo.Lattices.GPU.Gather
open Fixed Hardware PtxSym
open Fixed.Unsigned (Word U64 Context)
open Raw

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable (p : Param) {C : Context} {Γ : List Ty}

abbrev inWidth := Raw.width p.hw _ p.positive
abbrev outWidth := Raw.width p.hw _ p.hd
abbrev indexWidth : Width := ⟨64,by decide⟩

def data (i : UInt64) (v : BitVec (inWidth p).n) : Data := ⟨i,unpack p.width v⟩

def cell (v : Word C (inWidth p).n) (j i : ℕ) :=
  v.slice (8*p.width*(i*p.degree+j)) (8*p.width)

def plan (k : U64 C) (v : Word C (inWidth p).n) : Word C (outWidth p).n :=
  Word.collectBlocks (fun j => Word.readOrZero p.count k (cell p v j)) p.degree

theorem plan_bits (k : U64 C) (v : Word C (inWidth p).n) (x : C.Input) :
    pack p.width p.degree (p.get (data p (k.value x) (v.bits x))) = (plan p k v).bits x := by
  apply Unsigned.block_ext
  intro j hj
  rw [pack,Unsigned.blockAt_pack _ j hj,plan]
  refine Eq.trans ?_ (Word.blockAt_collect (w := 8*p.width)
    (fun a => Word.readOrZero p.count k (cell p v a)) x j hj).symm
  rw [Word.bits_readOrZero (by have := p.limit;omega)]
  change BitVec.ofNat (8*p.width) (if (k.value x).toNat < p.count then
      unpack p.width (v.bits x) ((k.value x).toNat*p.degree+j) else 0).toNat =
    if (k.value x).toNat < p.count then (cell p v j (k.value x).toNat).bits x else 0
  split
  · rw [cell,Word.bits_slice]
    exact unpack_bits p.hw (v.bits x) ((k.value x).toNat*p.degree+j)
  · rfl

def gpu (read : Env Γ → Data) : Kernel 2 Γ [.uint (outWidth p)] where
  image := gatherArt
  call x := p.call (read x)
  coinBytes := 0
  run x _ := .cons ⟨pack p.width p.degree (p.get (read x))⟩ .nil
  encode := Raw.reply p.hw p.hd
  faithful := Raw.faithful p.hw p.hd

theorem realized (read : Env Γ → Data) {clear : Bool} (valid : ∀ x, p.Valid clear (read x))
    (fits : p.Fits) : (gpu p read).NativeRealizes (p.bind clear) := by
  refine ⟨gather_kernel,gather_ptx_decoded,fun x => ⟨?_,?_⟩⟩
  · change (p.call (read x)).Fits 0
    simp [Param.call,Native.call,Param.inputs,Param.sizes,Call.Fits,
      Fin.sum_univ_two,Raw.length p.hw,ofWords_size]
    unfold Param.Fits at fits
    omega
  · intro b hb
    rw [empty_of_size hb]
    change (p.bind clear).Executes (p.call (read x)) _ _
      (Reply.single 0 (encode p.width p.degree (pack p.width p.degree (p.get (read x)))))
    rw [encode_pack p.hw]
    exact terminates p (read x) (valid x)

abbrev ports := [Ty.uint indexWidth,Ty.uint (inWidth p)]

def column := Unsigned.twoInputs ⟨"ExtractCoefficient",by decide⟩ (outWidth p)
  (plan p (Unsigned.left indexWidth _) (Unsigned.right _ _))

def columnGPU := gpu (Γ := ports p) p fun x =>
  data p ⟨(x.get .here).data⟩ (x.get (.prev .here)).data

theorem column_correct (h : p.Fits) : (columnGPU p).NativeCorrect (column p) (p.bind true) := by
  refine ⟨realized p _ (fun _ => .inr rfl) h,rfl,?_⟩
  intro x _
  exact congrArg (fun z => Bundle.cons (Val.mk (t := .uint (outWidth p)) z) .nil)
    (plan_bits p (Unsigned.left indexWidth _) (Unsigned.right _ _)
      ((x.get .here).data,(x.get (.prev .here)).data))

variable {w m n : ℕ} (hw : w = 4 ∨ w = 8) (hm : 0 < m) (limit : m < 2^32)

def coefficients (hw : w = 4 ∨ w = 8) (hm : 0 < m) (limit : m < 2^32) : Param := ⟨w,m,m,1,hw,hm,by decide,limit,by decide,by simp⟩

abbrev extractCoefficient := column (coefficients hw hm limit)
abbrev extractCoefficientGPU := columnGPU (coefficients hw hm limit)

theorem extractCoefficient_correct :
    (extractCoefficientGPU hw hm limit).NativeCorrect (extractCoefficient hw hm limit)
      ((coefficients hw hm limit).bind true) := by
  apply column_correct
  simp only [Param.Fits,coefficients]
  rcases hw with rfl|rfl <;> omega

theorem extractCoefficient_getD (i : UInt64) (v : BitVec (8*w*m)) :
    (coefficients hw hm limit).get (data (coefficients hw hm limit) i v) 0 =
      (List.ofFn (fun j : Fin m => unpack w v j.val)).getD i.toNat 0 := by
  by_cases hi : i.toNat < m <;> simp [Param.get,data,coefficients,List.getD,hi]
  rfl

variable (hn : 0 < n) (le : n ≤ m)

def prefixShape (hw : w = 4 ∨ w = 8) (limit : m < 2^32) (hn : 0 < n) (le : n ≤ m) : Param :=
  ⟨w,m,1,n,hw,by decide,hn,by decide,
    le.trans (limit.le.trans (by decide)),by rw [Nat.one_mul];exact le⟩

def slice :=
  let q := prefixShape hw limit hn le
  Unsigned.oneInput ⟨"Slice",by decide⟩ (outWidth q)
    (Word.collectBlocks (fun j => cell q (Unsigned.input (inWidth q)) j 0) q.degree)

def sliceGPU :=
  let q := prefixShape hw limit hn le
  gpu (Γ := [.uint (inWidth q)]) q (fun x => data q 0 (x.get .here).data)

theorem slice_correct :
    (sliceGPU hw limit hn le).NativeCorrect (slice hw limit hn le) ((prefixShape hw limit hn le).bind false) := by
  let q := prefixShape hw limit hn le
  have fits : q.Fits := by
    simp only [Param.Fits,q,prefixShape]
    rcases hw with rfl|rfl <;> omega
  refine ⟨realized q _ (fun _ => .inl q.hc) fits,rfl,?_⟩
  intro x _
  apply congrArg (fun z => Bundle.cons (Val.mk (t := .uint (outWidth q)) z) .nil)
  change pack w n (q.get (data q 0 (x.get .here).data)) =
    (Word.collectBlocks (fun j => cell q (Unsigned.input (inWidth q)) j 0) q.degree).bits (x.get .here).data
  apply Unsigned.block_ext
  intro i hi
  rw [pack,Unsigned.blockAt_pack _ i hi]
  refine Eq.trans ?_ (Word.blockAt_collect (w := 8*q.width)
    (fun j => cell q (Unsigned.input (inWidth q)) j 0) (x.get .here).data i hi).symm
  refine Eq.trans (unpack_bits hw (x.get .here).data (0*n+i)) ?_
  exact (Word.bits_slice (Unsigned.input (inWidth q)) (8*q.width*(0*q.degree+i))
    (8*q.width) (x.get .here).data).symm

theorem slice_take (v : BitVec (8*w*m)) :
    (List.ofFn fun i : Fin n =>
      (prefixShape hw limit hn le).get (data (prefixShape hw limit hn le) 0 v) i.val) =
      (List.ofFn (fun j : Fin m => unpack w v j.val)).take n := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left le]
  · intro i h₁ h₂
    rw [List.getElem_ofFn,List.getElem_take,List.getElem_ofFn]
    change unpack w v (0*n+i) = _
    rw [Nat.zero_mul,Nat.zero_add]

end SigabaNeo.Lattices.GPU.Gather
