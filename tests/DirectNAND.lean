import PE.ExpLUT.Component
import SigabaNeoStd.Circuit.RingOps.Gaussian
import SigabaNeoStd.Circuit.Direct.Library
import SigabaNeoStd.Circuit.WordComponent
import SigabaNeoStd.Lattices.PKE.Regev.Component

namespace SigabaNeo.Tests.DirectNAND
open SigabaNeo.Circuit SigabaNeo.Circuit.Direct SigabaNeo.Circuit.Direct.Block
open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.PowerOfTwo
open AdvancedCryptography.ExpLUT.Arch SigabaNeo.Lattices.PKE.Regev
set_option maxHeartbeats 8000000

def compareKernel (d : Component) (ps : List Nat) (xs : List (List Nat)) (cs : List Bool := []) :
    IO Unit := do
  let some k := library d.name ps | throw (IO.userError s!"no block for {d.name}")
  let a := k.eval d ps xs cs
  let b := if d.require ps xs then some (d.meaning ps xs cs) else none
  unless a == b do
    throw (IO.userError s!"{d.name} {ps} {xs} {cs} returned {a}, expected {b}")

def check : IO Unit := do
  for w in [1:4] do
    let q := 2^w
    for x in [:q] do
      for y in [:q] do
        for (c,n,v) in [(add w,w+1,x+y),(sub w,w+1,x+q-y),(mul w (2*w),2*w,x*y),
            (lt w,1,(decide (x<y)).toNat),(Block.eq w,1,(decide (x=y)).toNat)] do
          let t := bits n (c.run (values w [x,y]))
          if t != v then throw (IO.userError s!"{w} {x} {y} {v} {t} {c.work}")
        for d in [Word.AddMod,Word.SubMod,Word.MulMod] do
          compareKernel d [w] [[x],[y],[q-1]]
        for d in [Word.MulAddMod,Word.ButterflyCT,Word.ButterflyGS] do
          compareKernel d [w] [[x],[y],[1],[q-1]]
        for d in [RAdd,RSub] do compareKernel d [1,1,w] [[x],[y]]
      compareKernel Decode [1,w] [[x]]
  compareKernel MatVec [2,2,3] [[1,2,3,4],[6,2],[0,4]]
  compareKernel TMatVec [2,2,3] [[1,2,3,4],[1,0]]
  compareKernel MaskDot [3,3] [[1,2,3],[1,0,1],[1]]
  compareKernel Decrypt [2,3] [[1,2],[3,4],[7]]
  compareKernel CBD [2,3,2] [] [true,true,false,true,false,false,true,false]
  compareKernel Ops.Uniform [2,3] [] [false,false,true,true,false,false]
  compareKernel Pack [2,3] [[1,0,0,0,1,1]]
  compareKernel Unpack [2,3] [[1,6]]
  compareKernel Frame [3] [[0,1,0]]
  compareKernel Const [3,11] []
  let a := [1,7,6,2]
  let b := [5,4,2,0]
  compareKernel MatMulT [2,1,2,2,3] [a,b]
  compareKernel VecMat [2,1,2,3] [a,b]
  compareKernel ScaleG [2,2,3] [a,b]
  compareKernel GInvT [1,2,3] [a]
  compareKernel GDec [2,2,3] [a]
  compareKernel RotBlocks [2,2,3,1,0] [a]
  for i in [:4] do
    compareKernel Aut [1,4,3,4,i,0] [a]
    compareKernel MonoMul [4,3,2,3] [[i]]
  for i in [:2] do
    compareKernel LutCoefs [4,3,2,2] [[0,3,1,2],[i]]
    -- The exponent is even for the second column, so the sign must be
    -- taken from the reduced monomial. The old route returned [0,1].
    compareKernel LutCoefs [1,3,1,1] [[0,0],[i]]
    compareKernel LutCoefs [2,3,2,2] [[1,0,3,2],[i]]
    compareKernel Aut [1,2,3,4,i,0] [[3,4]]
    compareKernel EncBit [4,3] [[i]]
    compareKernel Mask [4,3] [[i],a]
  let cs := [true,true,true,false,false,true]
  compareKernel SampleU [1,2,3] [] cs
  compareKernel SampleBit [2,2,3] [] [true,false]
  compareKernel SampleCBD [1,1,3,3] [] cs
  compareKernel SampleFlood [1,1,3,6] [] cs
  let bits := List.range (SigabaNeo.Lattices.Trapdoor.MP12.Dyadic.tapeBits 1)
  for pattern in [0, 1, 7, 103] do
    compareKernel SampleGaussian [1,1,3,1] [] (bits.map fun i => pattern.testBit (i % 7))
  -- A one-step decreasing run rejects each of the eight proposals.
  let reject := [false, true, true] ++ List.replicate 25 false
  compareKernel SampleGaussian [1,1,3,1] [] (List.replicate 8 reject).flatten
  for i in [:8] do
    compareKernel Ops.PortRead [2,3,1,5,3] [[2,5],[i]]
    compareKernel Ops.QueryRead [2,3,2,3,5,4] [[2,5],[i,7]]
    compareKernel Ops.PortWrite [2,3,5,3] [[1,1,0,0,1],[i]]
    compareKernel Ops.KeyEq [4,3] [[0,1,1,1],[i],[0,1,0,0],[i]]
    compareKernel Ops.LenRegion [2,2,3] [[i]]
    compareKernel DecodeLR [6,3] [[1,1,0,1,0,0],[i],[0],[1]]
  let sample := frameBits (frameBits (frameBits [true,false,true])) ++ frameBits [false,true]
  let word := bitsToNats sample
  for len in [0,4,word.length-2,word.length] do
    compareKernel ParseSample [1,1,3,word.length,6] [word,[len]]
  let frameData := [1,1,0,1,0,1,1,0]
  for l in [:10] do
    for j in [:3] do
      compareKernel Field [8,4,2,j,3,0] [frameData,[l]]
      compareKernel Field [8,4,2,j,2,1] [frameData,[l]]
  compareKernel Field [3,2,1,0,3,0] [[1,0,1],[3]]
  -- An empty first field followed by an unterminated second field.
  compareKernel Field [3,2,1,0,1,0] [[0,1,0],[3]]
  compareKernel Field [4,3,1,0,1,0] [[0,1,0,0],[3]]
  for l in [:8] do
    for x in [:16] do
      let word := (List.range 4).map fun j => ((x : Nat).testBit j).toNat
      compareKernel Field [4,3,1,0,2,0] [word,[l]]
      compareKernel Field [4,3,2,1,1,1] [word,[l]]
  compareKernel TableParse [0,2,2,8,4] [frameData,[8]]
  compareKernel TableParse [1,2,0,8,4] [frameData,[0]]
  compareKernel TableParse [1,0,1,0,0] [[],[0]]
  compareKernel TableParse [1,2,1,8,4] [frameData,[8]]
  compareKernel TableParse [1,2,1,256,9] [List.replicate 256 1,[256]]
  compareKernel TableParse [3,2,2,8,4] [frameData,[5]]
  -- Three states need ten address bits. The last 256 addresses repeat
  -- the first 256, including their output bits.
  let valid := (List.range 1024).map fun i => (i%768)%5%2
  compareKernel TableParse [3,3,1,1024,11] [valid,[1024]]
  compareKernel TableParse [3,3,1,1024,11] [valid.set 768 1,[1024]]
  compareKernel TableParse [3,3,1,1024,11] [valid,[1023]]

#eval check
end SigabaNeo.Tests.DirectNAND
