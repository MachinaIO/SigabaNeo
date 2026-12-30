import SigabaNeoStd.Lattices.GPU.Buffers
import SigabaNeoStd.Circuit.Unsigned.Operations

/-! Compile a statically indexed array of word expressions to a single named
`Fixed.Subcircuit`. The execution proofs range over raw, possibly unreduced inputs. -/
namespace SigabaNeo.Lattices.GPU

open Fixed Hardware Hardware.PTX PtxSym
open Fixed.Unsigned (Word U64 Context Title)

abbrev port (n : ℕ) (hn : 0 < n) := Ty.uint (wordsWidth n hn)

abbrev Words := ℕ → UInt64
abbrev Wires (C : Context) := ℕ → U64 C

abbrev UnaryNet := {C : Context} → Wires C → Wires C
abbrev BinaryNet := {C : Context} → Wires C → Wires C → Wires C

variable {n m k : ℕ}

def unaryCircuit (title : Title) (hm : 0 < m) (hn : 0 < n) (g : UnaryNet) :
    Subcircuit [port m hm] [port n hn] :=
  let x := Unsigned.input (wordsWidth m hm)
  Unsigned.oneInput title (wordsWidth n hn) (Word.collect (g x.atWord) n)

/-- ABI tables are static parameters of the subcircuit. The number of
CUDA input views may therefore exceed the number of circuit operands. -/
def unaryWith {a : ℕ} (hm : 0 < m) (hn : 0 < n) (art : Artifact)
    (make : ByteArray → Call a) (f : Words → Words) : Kernel a [port m hm] [port n hn] :=
  let u := fun x : Env [port m hm] => buffer (n := m) (x.get .here).data
  vectorKernel hn art (fun x => make (u x)) 0 fun x _ => f (wordAt (u x))

def unaryKernel (hm : 0 < m) (hn : 0 < n) (art : Artifact) (params : List UInt64)
    (f : Words → Words) : Kernel 1 [port m hm] [port n hn] :=
  unaryWith hm hn art (fun u => ⟨singleThreadPtxConfig, params, fun _ => u, fun _ => 8*n, 0⟩) f

def binaryCircuit (title : Title) (hm : 0 < m) (hk : 0 < k) (hn : 0 < n) (g : BinaryNet) :
    Subcircuit [port m hm, port k hk] [port n hn] :=
  let x := Unsigned.left (wordsWidth m hm) (wordsWidth k hk)
  let y := Unsigned.right (wordsWidth m hm) (wordsWidth k hk)
  Unsigned.twoInputs title (wordsWidth n hn) (Word.collect (g x.atWord y.atWord) n)

def binaryWith {a : ℕ} (hm : 0 < m) (hk : 0 < k) (hn : 0 < n) (art : Artifact)
    (make : ByteArray → ByteArray → Call a) (f : Words → Words → Words) :
    Kernel a [port m hm, port k hk] [port n hn] :=
  let a := fun x : Env [port m hm, port k hk] => buffer (n := m) (x.get .here).data
  let b := fun x : Env [port m hm, port k hk] => buffer (n := k) (x.get (.prev .here)).data
  vectorKernel hn art (fun x => make (a x) (b x)) 0 fun x _ => f (wordAt (a x)) (wordAt (b x))

def binaryKernel (hm : 0 < m) (hk : 0 < k) (hn : 0 < n) (art : Artifact)
    (params : List UInt64) (f : Words → Words → Words) :
    Kernel 2 [port m hm, port k hk] [port n hn] :=
  binaryWith hm hk hn art (fun u v => ⟨singleThreadPtxConfig, params, ![u,v], fun _ => 8*n, 0⟩) f

theorem unary_with_correct {a : ℕ} {order : ExecutionOrder} {hm : 0 < m} {hn : 0 < n}
    {art : Artifact} {prog : PtxProgram} {make : ByteArray → Call a}
    {title : Title} {g : UnaryNet} {f : Words → Words}
    (hd : decodePtx art = some prog)
    (hfit : ∀ u : ByteArray, u.size = 8*m → (make u).Fits 0)
    (hrun : ∀ u : ByteArray, u.size = 8*m → (make u).Executes prog ByteArray.empty
      ⟨0, fun _ => ofWords n (f (wordAt u))⟩ order)
    (heval : ∀ {C : Context} (v : Wires C) (x : C.Input) (i : ℕ), i < n →
      (g v i).value x = f (fun j => (v j).value x) i) :
    (unaryWith hm hn art make f).Correct (unaryCircuit title hm hn g) order := by
  refine ⟨?_, rfl, ?_⟩
  · unfold unaryWith
    refine vector_realizes hd (fun x => hfit _ (buffer_size _)) (fun x b hb => ?_)
    rw [empty_of_size hb]
    exact hrun _ (buffer_size _)
  · intro x r
    let v := Unsigned.input (wordsWidth m hm)
    let a : BitVec (64*m) := (x.get .here).data
    have he : packWords n (f (wordAt (buffer a))) = (Word.collect (g v.atWord) n).bits a := by
      apply packWords_eq_collect
      intro i hi
      refine Eq.trans ?_ (heval v.atWord a i hi).symm
      have ha : wordAt (buffer a) = fun j => (v.atWord j).value a := by
        funext j
        exact (wordAt_buffer a j).trans (Word.value_atWord v j a).symm
      rw [ha]
    exact congrArg (fun z => (Bundle.cons (Val.mk (t := port n hn) z) .nil)) he

theorem binary_with_correct {a : ℕ} {order : ExecutionOrder} {hm : 0 < m} {hk : 0 < k} {hn : 0 < n}
    {art : Artifact} {prog : PtxProgram} {make : ByteArray → ByteArray → Call a}
    {title : Title} {g : BinaryNet} {f : Words → Words → Words}
    (hd : decodePtx art = some prog)
    (hfit : ∀ u v : ByteArray, u.size = 8*m → v.size = 8*k → (make u v).Fits 0)
    (hrun : ∀ u v : ByteArray, u.size = 8*m → v.size = 8*k → (make u v).Executes prog ByteArray.empty
      ⟨0, fun _ => ofWords n (f (wordAt u) (wordAt v))⟩ order)
    (heval : ∀ {C : Context} (u v : Wires C) (x : C.Input) (i : ℕ), i < n →
      (g u v i).value x = f (fun j => (u j).value x) (fun j => (v j).value x) i) :
    (binaryWith hm hk hn art make f).Correct (binaryCircuit title hm hk hn g) order := by
  refine ⟨?_, rfl, ?_⟩
  · unfold binaryWith
    refine vector_realizes hd (fun x => hfit _ _ (buffer_size _) (buffer_size _)) (fun x b hb => ?_)
    rw [empty_of_size hb]
    exact hrun _ _ (buffer_size _) (buffer_size _)
  · intro x r
    let u := Unsigned.left (wordsWidth m hm) (wordsWidth k hk)
    let v := Unsigned.right (wordsWidth m hm) (wordsWidth k hk)
    let a : BitVec (64*m) := (x.get .here).data
    let b : BitVec (64*k) := (x.get (.prev .here)).data
    have he : packWords n (f (wordAt (buffer a)) (wordAt (buffer b))) =
        (Word.collect (g u.atWord v.atWord) n).bits (a, b) := by
      apply packWords_eq_collect
      intro i hi
      refine Eq.trans ?_ (heval u.atWord v.atWord (a, b) i hi).symm
      have ha : wordAt (buffer a) = fun j => (u.atWord j).value (a, b) := by
        funext j
        exact (wordAt_buffer a j).trans (Word.value_atWord u j (a, b)).symm
      have hb : wordAt (buffer b) = fun j => (v.atWord j).value (a, b) := by
        funext j
        exact (wordAt_buffer b j).trans (Word.value_atWord v j (a, b)).symm
      rw [ha, hb]
    exact congrArg (fun z => (Bundle.cons (Val.mk (t := port n hn) z) .nil)) he

theorem unary_correct {hm : 0 < m} {hn : 0 < n} {art : Artifact} {prog : PtxProgram}
    {params : List UInt64} {title : Title} {g : UnaryNet} {f : Words → Words}
    (hd : decodePtx art = some prog)
    (hfit : 8*m + 8*n + params.length*8 + (68*1024*1024 + 48) < 2^47)
    (hrun : ∀ a : Fin 1 → ByteArray, (∀ i, (a i).size = 8*m) →
      ptxSemantics.Terminates prog (some singleThreadPtxConfig) params 1 1 a (fun _ => 8)
        ByteArray.empty (fun _ => 8*n) (fun _ => 8) 0 [] 0
        (fun _ => ofWords n (f (wordAt (a 0)))))
    (heval : ∀ {C : Context} (v : Wires C) (x : C.Input) (i : ℕ), i < n →
      (g v i).value x = f (fun j => (v j).value x) i) :
    (unaryKernel hm hn art params f).Correct (unaryCircuit title hm hn g) := by
  unfold unaryKernel
  refine unary_with_correct hd ?_ (fun u hu => hrun (fun _ => u) (fun _ => hu)) heval
  intro u hu
  simp [Call.Fits]
  omega

theorem binary_correct {hm : 0 < m} {hk : 0 < k} {hn : 0 < n} {art : Artifact}
    {prog : PtxProgram} {params : List UInt64} {title : Title} {g : BinaryNet}
    {f : Words → Words → Words}
    (hd : decodePtx art = some prog)
    (hfit : 8*m + 8*k + 8*n + params.length*8 + (68*1024*1024 + 72) < 2^47)
    (hrun : ∀ a : Fin 2 → ByteArray, (a 0).size = 8*m → (a 1).size = 8*k →
      ptxSemantics.Terminates prog (some singleThreadPtxConfig) params 2 1 a (fun _ => 8)
        ByteArray.empty (fun _ => 8*n) (fun _ => 8) 0 [] 0
        (fun _ => ofWords n (f (wordAt (a 0)) (wordAt (a 1)))))
    (heval : ∀ {C : Context} (u v : Wires C) (x : C.Input) (i : ℕ), i < n →
      (g u v i).value x = f (fun j => (u j).value x) (fun j => (v j).value x) i) :
    (binaryKernel hm hk hn art params f).Correct (binaryCircuit title hm hk hn g) := by
  unfold binaryKernel
  refine binary_with_correct hd ?_ (fun u v hu hv => hrun ![u,v] hu hv) heval
  intro u v hu hv
  simp [Call.Fits, Fin.sum_univ_two]
  omega

end SigabaNeo.Lattices.GPU
