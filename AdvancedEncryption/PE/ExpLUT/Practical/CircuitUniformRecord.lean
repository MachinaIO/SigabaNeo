import PE.ExpLUT.Practical.CircuitUniformNext

/-! The fixed layer parser rejects invalid fields and nonzero padding.
The two projections are evaluated in parallel, one with zero ciphertext. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.DecNet
open Compact SigabaNeo.Lattices
variable {p : Params} {S : Type} {G H : Ctx S} {α β : Type}
variable (h : FinitePE.Fits p)

abbrev Reg (p : Params) := Bool × Box p × Box p
abbrev RegW (p : Params) : Ctx S → (S → Reg p) → Type :=
  Both Known (Both (BoxW p) (BoxW p))
def regCode := bit.pair ((boxCode h).pair (boxCode h))
def regCost (p : Params) := 0+(boxCost p+boxCost p)
def regParser : Parser (regCode h) (RegW (S := S) p) (regCost p) :=
  bitParser.prod ((boxParser h).prod (boxParser h))

def initialReg (p : Params) : Reg p := (true,0,0)
def compute (K : PK p) (C : CT p) (first last : Bool) (w : Row p) (y : Reg p) : Reg p :=
  (y.1 && !last, nextBox K C w first y.1 (!last) y.2.1, nextBox K 0 w first y.1 (!last) y.2.2)

def computeCost (p : Params) := 1+(1+(nextFee p+nextFee p))

include h in
def computeNet {K : S → PK p} {C : S → CT p} {w : S → Row p}
    {y : S → Reg p} {b d : S → Bool} (k : PublicW p G K) (c : CipherW p G C)
    (first : Known G b) (last : Known G d) (v : RowW p G w) (x : RegW p G y) :
    Σ H, Plan G H (computeCost p) ×' RegW p H
      (fun t => compute (K t) (C t) (b t) (d t) (w t) (y t)) := by
  obtain ⟨_,l,n⟩ := gate last last (fun a _ => !a)
  obtain ⟨M,r,f⟩ := gate (x.1.up l) n (· && ·)
  let e := (l.seq r).sub
  let a := (publicParser h).stable e k
  let u := (rowParser h).stable e v
  let z := (regParser h).stable e x
  obtain ⟨_,s,j⟩ := ((nextNet h a ((cipherParser h).stable e c) u (first.inc e) z.1 (n.up r) z.2.1).both
    (nextNet h a zeroCT u (first.inc e) z.1 (n.up r) z.2.2) (boxParser h).stable) M (Sub.refl _)
  exact ⟨_,l.seq (r.seq s),f.up s,j⟩

abbrev Record (p : Params) (α : Type) := α × Bool × Bool × Row p × Reg p

namespace View
variable (V : View p α)
def fieldsCode := V.code.pair (bit.pair (bit.pair ((rowCode p).pair (regCode h))))
def parseFee := V.work+(0+(0+(rowCost p+regCost p)))
abbrev Fields (V : View p α) : Ctx S → (S → Record p α) → Type :=
  Both V.W (Both Known (Both Known (Both (RowW p) (RegW p))))

def fieldsParser : Parser (fieldsCode h V) (Fields (S := S) V) V.parseFee :=
  V.parser.prod (bitParser.prod (bitParser.prod ((rowParser h).prod (regParser h))))

def call (a : Record p α) : Option (Reg p) :=
  if a.2.2.2.2.1 || decide ((rowCode p).code.enc a.2.2.2.1 = (rowCode p).code.enc (blank h)) then
    some (compute (V.pk a.1) (V.ct a.1) a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
  else none

noncomputable def pass := stage (fieldsCode h V) (regCode h) 0 (fun y _ => call h V y)

def callFee (p : Params) := verifyCost (rowCode p).bits+1+computeCost p

def callNet {x : S → Record p α} (y : Fields V G x) :
    Build G (callFee p) (Encoded (regCode h)) (fun t => call h V (x t)) := by
  let v := y.2.2.2.1
  have b : Bits G (rowCode p).bits (fun _ => (rowCode p).code.enc (blank h)) :=
    ⟨fun _ => (rowCode p).code.length _,fun _ _ => kc _⟩
  obtain ⟨_,l,f⟩ := EncNet.compare (bitsOfEnc ((rowParser h).out v)) b (kc true)
  obtain ⟨D,r,g⟩ := gate (y.2.2.2.2.1.up l) f (· || ·)
  have w := (fieldsParser h V).stable (l.seq r).sub y
  obtain ⟨_,s,k⟩ := computeNet h (V.pub w.1) (V.cipher w.1)
    w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
  refine ⟨_,(l.seq r).seq s,?_,_,(regParser h).out k,?_⟩
  · convert g.up s using 1
    funext t
    simp only [call,Bool.true_and]
    split <;> simp_all only [Option.isSome_some,Option.isSome_none,Bool.not_eq_true]
  · intro t h'
    simp only [call] at h' ⊢
    split at h' <;> simp_all only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]

end View
end ExpLUTSaved.Uniform.Depth
