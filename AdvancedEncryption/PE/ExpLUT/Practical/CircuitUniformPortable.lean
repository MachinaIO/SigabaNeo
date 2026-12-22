import PE.ExpLUT.Practical.CircuitUniformRationalInstances

/-! Serialization of reusable blocks of binary instructions. No wire
or truth table is assumed to be a constant of the transducer. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Portable
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Batch Batch.Macro
open Turing.MultiTapeTM ComputableTidilyInPolyTime
open ExpLUTSaved.Recipe (Table)
open Assembler (Op truth)
variable {A B : Type} {E : A ↪ List Bool} {F : B ↪ List Bool}
variable {a b c d i j m n r u v : A → ℕ}

def encTruth : Table ↪ List Bool := ⟨truth,by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ v
  simpa [truth] using v⟩
def encLiteral : Option Bool ↪ List Bool := ⟨Assembler.lit,by
  rintro (_|b) (_|c) e <;> simp_all [Assembler.lit]⟩

@[fun_prop] theorem truth_pt : ComputableTidilyInPolyTime truth encTruth encBits :=
  of_eq (fun _ => rfl)
@[fun_prop] theorem lit_pt : ComputableTidilyInPolyTime Assembler.lit encLiteral encBits :=
  of_eq (fun _ => rfl)

def encRef : Ref ↪ List Bool :=
  ⟨fun x => (encPair encUnary (encLiteral)) (x.addr,x.lit),by
    intro x y e
    have h := (encPair encUnary (encLiteral)).injective e
    cases x; cases y
    simpa using h⟩

theorem splitRef : ComputableTidilyInPolyTime
    (fun x : Ref => (x.addr,x.lit)) encRef
    (encPair encUnary (encLiteral)) := of_eq (fun _ => rfl)

@[fun_prop] theorem Ref_addr : ComputableTidilyInPolyTime Ref.addr encRef encUnary :=
  splitRef.fst'
@[fun_prop] theorem Ref_lit : ComputableTidilyInPolyTime Ref.lit encRef encLiteral :=
  splitRef.snd'

abbrev encRefs := encList encRef
def encBin : Bin ↪ List Bool :=
  ⟨fun x => (encPair encUnary (encPair encUnary (encPair encTruth (encUnary)))) (x.a,x.b,x.fn,x.dst),by
    intro x y e
    have h := (encPair encUnary (encPair encUnary (encPair encTruth (encUnary)))).injective e
    cases x; cases y
    simpa using h⟩

theorem splitBin : ComputableTidilyInPolyTime
    (fun x : Bin => (x.a,x.b,x.fn,x.dst)) encBin
    (encPair encUnary (encPair encUnary (encPair encTruth (encUnary)))) := of_eq (fun _ => rfl)

@[fun_prop] theorem Bin_a : ComputableTidilyInPolyTime Bin.a encBin encUnary :=
  splitBin.fst'
@[fun_prop] theorem Bin_b : ComputableTidilyInPolyTime Bin.b encBin encUnary :=
  splitBin.snd'.fst'
@[fun_prop] theorem Bin_fn : ComputableTidilyInPolyTime Bin.fn encBin encTruth :=
  splitBin.snd'.snd'.fst'
@[fun_prop] theorem Bin_dst : ComputableTidilyInPolyTime Bin.dst encBin encUnary :=
  splitBin.snd'.snd'.snd'

abbrev encOps := encList encBin
def encKernel : Kernel ↪ List Bool :=
  ⟨fun x => (encPair encOps (encPair encRef (encRefs))) (x.ops,x.flag,x.out),by
    intro x y e
    have h := (encPair encOps (encPair encRef (encRefs))).injective e
    cases x; cases y
    simpa using h⟩

theorem splitKernel : ComputableTidilyInPolyTime
    (fun x : Kernel => (x.ops,x.flag,x.out)) encKernel
    (encPair encOps (encPair encRef (encRefs))) := of_eq (fun _ => rfl)

@[fun_prop] theorem Kernel_ops : ComputableTidilyInPolyTime Kernel.ops encKernel encOps :=
  splitKernel.fst'
@[fun_prop] theorem Kernel_flag : ComputableTidilyInPolyTime Kernel.flag encKernel encRef :=
  splitKernel.snd'.fst'
@[fun_prop] theorem Kernel_out : ComputableTidilyInPolyTime Kernel.out encKernel encRefs :=
  splitKernel.snd'.snd'

def encScan : Depth.Scan ↪ List Bool :=
  ⟨fun x => (encPair encUnary (encPair encUnary (encPair encUnary (encPair encBits (encKernel))))) (x.fixed,x.col,x.row,x.seed,x.kernel),by
    intro x y e
    have h := (encPair encUnary (encPair encUnary (encPair encUnary (encPair encBits (encKernel))))).injective e
    cases x; cases y
    simpa using h⟩

theorem splitScan : ComputableTidilyInPolyTime
    (fun x : Depth.Scan => (x.fixed,x.col,x.row,x.seed,x.kernel)) encScan
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encBits (encKernel))))) := of_eq (fun _ => rfl)

@[fun_prop] theorem Scan_fixed : ComputableTidilyInPolyTime Depth.Scan.fixed encScan encUnary :=
  splitScan.fst'
@[fun_prop] theorem Scan_col : ComputableTidilyInPolyTime Depth.Scan.col encScan encUnary :=
  splitScan.snd'.fst'
@[fun_prop] theorem Scan_row : ComputableTidilyInPolyTime Depth.Scan.row encScan encUnary :=
  splitScan.snd'.snd'.fst'
@[fun_prop] theorem Scan_seed : ComputableTidilyInPolyTime Depth.Scan.seed encScan encBits :=
  splitScan.snd'.snd'.snd'.fst'
@[fun_prop] theorem Scan_kernel : ComputableTidilyInPolyTime Depth.Scan.kernel encScan encKernel :=
  splitScan.snd'.snd'.snd'.snd'

@[fun_prop] theorem makeRef {g : A → Option Bool} (x : ComputableTidilyInPolyTime a E encUnary)
    (y : ComputableTidilyInPolyTime g E encLiteral) :
    ComputableTidilyInPolyTime (fun t => Ref.mk (a t) (g t)) E encRef :=
  (prod x y).of_enc_eq (fun _ => rfl)

@[fun_prop] theorem makeBin {g : A → Table} (x : ComputableTidilyInPolyTime a E encUnary)
    (y : ComputableTidilyInPolyTime b E encUnary) (w : ComputableTidilyInPolyTime g E encTruth)
    (z : ComputableTidilyInPolyTime d E encUnary) :
    ComputableTidilyInPolyTime (fun t => Bin.mk (a t) (b t) (g t) (d t)) E encBin :=
  (prod x (prod y (prod w z))).of_enc_eq (fun _ => rfl)

end ExpLUTSaved.Uniform.Portable
