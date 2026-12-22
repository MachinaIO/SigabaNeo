import PE.ExpLUT.Practical.IR.RowPass

/-! Compile the predicate once, consume its recorded steps for an arbitrary sequence of ciphertexts. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Eval
open ExpLUTIR.Micro

variable (h : Two p) (K : PK p) (C : CT p) (F : FinitePE.BP p)

def entry (i : Fin F.depth) (e : Fin p.W) : R p :=
  ∑ u : Fin p.W,
    let z := F.lookup i u
    let t := group p e * (2*p.n-u.val)
    if i.val+1 = F.depth then mono t ((z : ZMod p.q) * (p.W : ZMod p.q)⁻¹)
    else mono (t+z) (p.W : ZMod p.q)⁻¹

/-- A cell makes one contraction through the digits of a LUT value.
Both passes use this code including the terminal lookup. -/
def reduce (i : Fin F.depth) (v : Fin p.W → Under p) (j : ℕ) : R p :=
  ∑ e : Fin p.W, ∑ k : Fin (2*p.tau), negacyclicMul (v e k)
    (Compact.dec p (k.val%p.tau)
      (negacyclicMul (entry F i e) (gad p (k.val/p.tau) j)))

abbrev Log := List (Fin F.depth × (Fin p.W → Cache p))

def prepare (h : Two p) : List (Fin F.depth) → Mat p → Mat p × Log F
  | [], A => (A,[])
  | i::is,A =>
    let spec := layout h (F.read i)
    let b := materialize (save K A spec)
    let A' := fun r => reduce F i fun e => (b e).output r
    let z := prepare h is A'
    (z.1,(i,b)::z.2)

def applyRows (h : Two p) : Log F → Under p → Under p
  | [], A => A
  | (i,b)::bs,A =>
    let spec := layout h (F.read i)
    let v := materialize (replay K C A spec b)
    applyRows h bs (reduce F i v)

def layer (A : FinitePE.Pair p) (i : Fin F.depth) : FinitePE.Pair p :=
  let B := multiply K C (F.read i) A
  let Y := fun e : Fin p.W => route K C B e
  (fun r j => ∑ e, product p (Y e).1 (lut F i e) r j,
   fun j => ∑ e, product p (fun _ => (Y e).2) (lut F i e) 0 j)

theorem split_layer (A : FinitePE.Pair p) (i : Fin F.depth) :
    let x := join K C A (layout h (F.read i))
    ((fun r => reduce F i fun e => (x e).1 r),reduce F i fun e => (x e).2) =
      layer K C F A i := by
  dsimp only
  rw [show join K C A (layout h (F.read i)) = _ from funext (rows h K C A (F.read i))]
  rfl

theorem split (is : List (Fin F.depth)) (A : FinitePE.Pair p) :
    let z := prepare K F h is A.1
    (z.1,applyRows K C F h z.2 A.2) = is.foldl (layer K C F) A := by
  induction is generalizing A with
  | nil => rfl
  | cons i is ih =>
    dsimp only
    rw [List.foldl_cons,← split_layer h K C F A i,← ih]
    rfl

theorem items (is : List (Fin F.depth)) (A : Mat p) :
    (prepare K F h is A).2.map Prod.fst = is := by
  induction is generalizing A with
  | nil => rfl
  | cons i is ih => simp only [prepare,List.map,ih]

def compile := prepare K F h (List.finRange F.depth) (toPublic K).init

def use (z : Log F) := applyRows K C F h z (atD C.2.2.1)

theorem reuse (cs : ℕ → CT p) :
    let z := compile h K F
    z.2.map Prod.fst = List.finRange F.depth ∧ z.1 = evalPublic K F ∧
      ∀ i, use h K (cs i) F z.2 = (evaluate K (cs i) F).2 := by
  refine ⟨items h K F _ _,?_,?_⟩
  · rw [← projection K 0 F]
    exact congrArg Prod.fst (split h K 0 F (List.finRange F.depth)
      ((toPublic K).init,atD (0 : CT p).2.2.1))
  · intro i
    exact congrArg Prod.snd (split h K (cs i) F (List.finRange F.depth)
      ((toPublic K).init,atD (cs i).2.2.1))
end Eval

end
end AdvancedEncryption.ExpLUT.Practical.IR
