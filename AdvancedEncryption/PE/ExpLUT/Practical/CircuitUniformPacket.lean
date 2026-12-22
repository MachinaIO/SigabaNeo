import PE.ExpLUT.Practical.CircuitUniformColumns

/-! An explicit binary description of a scheduled kernel. Every operation
is serialized as three primitive addressed gate commands. Address space is
bounded by the size of this stream, which uses unary indices. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Batch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
open ExpLUTSaved.Recipe (Body Table Source Step)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

open Assembler (Cmd Op unary lit truth)
variable {m n r : ℕ}

def Bin.bits (x : Bin) :=
  Op.load.tag ++ lit none ++ unary x.a ++
    (Op.combine.tag ++ truth x.fn ++ lit none ++ unary x.b) ++ (Op.save.tag ++ unary x.dst)

def Ref.bits (k : Assembler.Op) (x : Ref) := k.tag ++ Assembler.lit x.lit ++ unary x.addr

def inputBits (m n : ℕ) :=
  Op.start.tag ++ (List.range n).flatMap (fun i => Op.copy.tag ++ unary (m+i)) ++
    (Op.check.tag ++ unary (m+n))

def Kernel.body (k : Kernel) :=
  k.ops.flatMap Bin.bits ++ Ref.bits .guard k.flag ++ k.out.flatMap (Ref.bits .emit)
def Kernel.stream (m n : ℕ) (k : Kernel) := inputBits m n ++ k.body
def Kernel.fileSize (m n : ℕ) (k : Kernel) := (k.stream m n).length
def Kernel.wire (m n : ℕ) (k : Kernel) : File m n (k.fileSize m n) := k.lower _
def Kernel.packet (m n : ℕ) (k : Kernel) :=
  unary m ++ unary (width m n (k.fileSize m n)) ++ k.stream m n

theorem cap_len (x : Bin) : x.top ≤ x.bits.length := by
  simp only [Bin.top,Bin.bits,List.length_append,Assembler.unary_length]
  omega

theorem ref_len (x : Ref) (k : Assembler.Op) : x.addr ≤ (Ref.bits k x).length := by
  simp only [Ref.bits,List.length_append,Assembler.unary_length]; omega

theorem len_le {α : Type} {x : α} {xs : List α} (h : x ∈ xs) (f : α → List Bool) :
    (f x).length ≤ (xs.flatMap f).length := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem h
  simp [List.flatMap_append]
  omega

theorem top_le (k : Kernel) : k.top ≤ k.body.length := by
  have le {α : Type} (xs : List α) (g : α → ℕ) (b : α → List Bool) (e : ∀ i, g i ≤ (b i).length) :
      (xs.map g).max?.getD 0 ≤ (xs.flatMap b).length := by
    cases h : (xs.map g).max? with
    | none => exact Nat.zero_le _
    | some j =>
      obtain ⟨v,d,rfl⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp h).1
      exact (e v).trans (len_le d _)
  have a := le k.ops Bin.top Bin.bits cap_len
  have b := le k.out Ref.addr (Ref.bits .emit) (fun i => ref_len i .emit)
  have c := ref_len k.flag .guard
  simp only [Kernel.top,Kernel.body,List.length_append]
  omega

theorem file_fits (k : Kernel) : k.top ≤ width m n (k.fileSize m n) := by
  have := top_le k
  simp only [width,Kernel.fileSize,Kernel.stream,List.length_append]
  omega

theorem input_bits (h : m+n ≤ r) :
    (Cmd.start :: Assembler.reader r m n).flatMap Cmd.bits = inputBits m n := by
  have l : List.range' m n = (List.range n).map (fun i => m+i) := by
    rw [List.range_eq_range']
    simp [List.map_add_range']
  simp only [Assembler.reader,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,
    Cmd.bits,Assembler.index,min_eq_left h,l,List.map_map,List.flatMap_map,
    Function.comp_def]
  unfold inputBits
  rw [List.append_assoc]
  congr 2
  apply List.flatMap_congr
  intro i hi
  simp only [min_eq_left (by have := List.mem_range.mp hi; omega : m+i ≤ r)]

theorem triple_bits (x : Bin) (h : x.top ≤ r) :
    (Assembler.triple (x.cap r)).flatMap Cmd.bits = x.bits := by
  simp only [Bin.top,max_le_iff] at h
  simp [Assembler.triple,Cmd.bits,Bin.cap,bounded,Assembler.ref,Assembler.rhs,
    min_eq_left h.1.1,min_eq_left h.1.2,min_eq_left h.2,Bin.bits]

theorem cap_bits (x : Ref) (k : Assembler.Op) (h : x.addr ≤ r) :
    k.tag ++ Assembler.ref (x.cap r) = Ref.bits k x := by
  simp [Assembler.ref,Ref.bits,Ref.cap,bounded,min_eq_left h]

theorem body_bits (k : Kernel) (h : k.body.length ≤ r) :
    ((k.lower r).steps.flatMap Assembler.triple ++
      Cmd.guard (k.lower r).guard :: (k.lower r).outputs.map Cmd.emit).flatMap Cmd.bits =
      k.body := by
  simp only [Kernel.lower,List.flatMap_append,List.flatMap_cons,List.flatMap_map,
    List.flatMap_assoc,List.map_map,Function.comp_def]
  have a : (k.ops.flatMap Bin.bits).length ≤ r := by
    simp only [Kernel.body,List.length_append] at h; omega
  have b : k.flag.addr ≤ r := by
    have := ref_len k.flag .guard
    simp only [Kernel.body,List.length_append] at h; omega
  have c : (k.out.flatMap (Ref.bits .emit)).length ≤ r := by
    simp only [Kernel.body,List.length_append] at h; omega
  have e := cap_bits k.flag .guard b
  rw [Cmd.bits,e,Kernel.body,List.append_assoc]
  congr 1
  · apply List.flatMap_congr
    intro x hx
    exact triple_bits x ((cap_len x).trans ((len_le hx _).trans a))
  · congr 1
    apply List.flatMap_congr
    intro x hx
    exact cap_bits x .emit ((ref_len x .emit).trans ((len_le hx _).trans c))

theorem packet_eq (k : Kernel) (m n : ℕ) :
    k.packet m n = (Assembler.dump (k.wire m n)).bits := by
  let r := width m n (k.fileSize m n)
  have h : m+n ≤ r := by unfold r width; omega
  have e : k.body.length ≤ r := by
    simp only [r,width,Kernel.fileSize,Kernel.stream,List.length_append]; omega
  unfold Kernel.packet Assembler.Dump.bits Assembler.dump
  dsimp only
  rw [List.append_assoc (Assembler.reader r m n),←List.cons_append,List.flatMap_append,input_bits h]
  exact congrArg (fun b => unary m ++ unary r ++ (inputBits m n ++ b)) (body_bits k e).symm

theorem packet_eval (k : Kernel) (t : ExpLUTSaved.EncNet.Frame m n) :
    let h : m+n ≤ width m n (k.fileSize m n) := by unfold width; omega
    eval t.2.val (Assembler.decode (k.packet m n)).gates t.1.val =
      k.run (view (ExpLUTSaved.EncNet.startStore h t)) := by
  intro h
  rw [packet_eq,Assembler.decode_bits,Assembler.dump_gates]
  change eval t.2.val (expand (k.wire m n)) t.1.val = _
  rw [expand,eval,List.foldl_append,kernel_exact]
  change (ExpLUTSaved.EncNet.startStore h t).out ++
    (Kernel.of (k.lower (width m n (k.fileSize m n)))).run _ = _
  rw [(EncNet.start_spec h).2,lower_exact k (file_fits k),List.nil_append]
  rfl

theorem Correct.packet {k : Kernel} {S : Stage} (h : Correct k S) (a w : List Bool)
    (e : w.length = S.coinCount) :
    eval a (Assembler.decode (k.packet S.coinCount S.inputBound)).gates w = S.eval a w := by
  let t : ExpLUTSaved.EncNet.Frame S.coinCount S.inputBound := (⟨w,e⟩,⟨a⟩)
  exact (packet_eval k t).trans (h.run a w _ e (initial_store _ t))

end ExpLUTSaved.Uniform.Batch
