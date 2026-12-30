import SigabaNeoStd.Lattices.GPU.Circuit.Switching.Output
import SigabaNeoStd.Lattices.GPU.Run.Switching.Execution

namespace SigabaNeo.Lattices.GPU.Switching
open Fixed Hardware PtxSym PtxSym.Block
open Fixed.Unsigned (Word U64 Context)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {m : Mode} {p : Param m}


/-! An ordinary capacity side condition. The bounds on instruction
operands alone do not ensure space for all the input tables at once. -/

def Dimensions.Fits (p : Dimensions m) :=
  8*(p.srcLen+p.tabLen+p.quadLen+p.outLen+p.scratchLen) + 24*(m.inputs+1) +
    16 + 68*1024*1024 < 2^47

def call (p : Param m) (x : Data) : Call m.inputs :=
  ⟨p.config,p.params,x.views p,p.sizes,p.scratch⟩

theorem call_fits (h : p.Fits) (x : Data) : (call p x).Fits 0 := by
  have sum : (∑ i, ((x.views p i).size + 8)) =
      8*(p.srcLen+p.tabLen+p.quadLen)+8*m.inputs := by
    cases m with
    | up =>
      refine Eq.trans (Fin.sum_univ_two (fun i : Fin 2 => (x.views p i).size+8)) ?_
      change (ofWords p.srcLen x.src).size + 8 + ((ofWords p.tabLen p.table).size+8) =
        8*(p.srcLen+p.tabLen+0)+8*2
      rw [ofWords_size,ofWords_size];omega
    | down =>
      refine Eq.trans (Fin.sum_univ_three (fun i : Fin 3 => (x.views p i).size+8)) ?_
      change (ofWords p.srcLen x.src).size + 8 + ((ofWords p.tabLen p.table).size+8) +
        ((ofWords p.quadLen x.quad).size+8) = 8*(p.srcLen+p.tabLen+p.quadLen)+8*3
      rw [ofWords_size,ofWords_size,ofWords_size];omega
  unfold Dimensions.Fits at h
  simp only [call,Call.Fits,sum,Fin.sum_univ_one,Dimensions.params,Dimensions.sizes,Dimensions.scratch,
    List.length_cons,List.length_nil]
  omega

def image : Mode → Artifact
  | .up _ => tableModUpArt
  | .down _ => tableModDownArt

abbrev srcWidth (d : Dimensions m) := wordsWidth d.srcLen d.src_pos
abbrev outWidth (d : Dimensions m) := wordsWidth d.outLen d.out_pos
abbrev tabWidth (d : Dimensions m) := wordsWidth d.tabLen d.tab_pos
abbrev quadWidth {add : Bool} (d : Dimensions (.down add)) := wordsWidth d.quadLen d.quad_pos

abbrev Table (d : Dimensions m) := { f : Values // RuntimeTable.Valid 49168 d.cols f }

def parameter (d : Dimensions m) (t : Table d) : Param m := ⟨d,t.val,t.property⟩

def loadTable (d : Dimensions m) (t : BitVec (tabWidth d).n) : Table d :=
  ⟨_,RuntimeTable.valid (by decide : 0 < 49168) d.cols (Unsigned.wordAt t)⟩

def operation {Γ : List Ty} (d : Dimensions m) (table : Env Γ → Table d)
    (read : Env Γ → Data) :=
  vectorKernel d.out_pos (image m) (fun e => call (parameter d (table e)) (read e)) 0
    (fun e _ => (parameter d (table e)).output (read e))

theorem realized {d : Dimensions m} {Γ : List Ty} {table : Env Γ → Table d} {read : Env Γ → Data}
    (dec : PTX.decodePtx (image m) = some (program m)) (h : d.Fits) :
    (operation d table read).Realizes .interleaved :=
  vector_realizes dec (fun e => call_fits (p := parameter d (table e)) h (read e))
    (fun e b _ => terminates _ (read e) b)

theorem table_agrees {d : Dimensions m} {C : Context} (t : Word C (tabWidth d).n) (r : C.Input) :
    (Tables.port d.cols t).Agrees (parameter d (loadTable d (t.bits r))) r := by
  intro i
  simp only [Tables.read,RuntimeTable.eval,Word.value_atWord]
  rfl

theorem table_bytes (d : Dimensions m) (t : BitVec (tabWidth d).n)
    (ht : RuntimeTable.Valid 49168 d.cols (Unsigned.wordAt t)) (x : Data) :
    (x.views (parameter d (loadTable d t)) m.tab) = buffer (n := d.tabLen) t := by
  change ofWords d.tabLen (RuntimeTable.decode 49168 d.cols (Unsigned.wordAt t)) = _
  rw [RuntimeTable.raw ht]
  rfl

abbrev single (p : Param m) := Unsigned.input (srcWidth p.toDimensions)

/-- A public table is folded into the gates. The ABI still takes the
original table view. The base view of a unary drop is zero-filled. -/
def unary (p : Param m) (title : Unsigned.Title) :=
  Unsigned.oneInput title (outWidth p.toDimensions)
    (Gates.result p.toDimensions (.fixed p.table) (single p) (.constant _ 0))

def plain (p : Param m) :
    Kernel m.inputs [.uint (srcWidth p.toDimensions)] [.uint (outWidth p.toDimensions)] :=
  operation p.toDimensions (fun _ => ⟨p.table,p.nonzero⟩) fun e =>
    Gates.inputs p.toDimensions (single p) (.constant _ 0) (e.get .here).data

theorem unary_correct (title : Unsigned.Title)
    (dec : PTX.decodePtx (image m) = some (program m)) (h : p.Fits) :
    (plain p).Correct (unary p title) .interleaved := by
  refine ⟨realized dec h,rfl,?_⟩
  intro e _
  have ht : (Tables.fixed p.table).Agrees (C := Unsigned.unary (srcWidth p.toDimensions))
      p (e.get .here).data := fun i => Word.value_lit _ _
  have eq := Gates.result_bits ht (single p) (.constant _ 0)
  exact congrArg (fun z => Bundle.cons (Val.mk (t := .uint (outWidth p.toDimensions)) z) .nil) eq

variable {e : ℕ} {add : Bool}

def rnsModUpUnary (p : Param (.up e)) := unary p ⟨"RnsModUpUnary",by decide⟩
def rnsModUpUnaryGPU (p : Param (.up e)) := plain p
def blockModSwitch (p : Param (.down false)) := unary p ⟨"BlockModSwitch",by decide⟩
def blockModSwitchGPU (p : Param (.down false)) := plain p

/-- Same table-based drop with addition disabled. -/
abbrev rnsModDownUnary := blockModSwitch
abbrev rnsModDownUnaryGPU := blockModSwitchGPU

abbrev upPorts (d : Dimensions (.up e)) := [Ty.uint (srcWidth d),Ty.uint (tabWidth d)]
abbrev upSource (d : Dimensions (.up e)) := Unsigned.left (srcWidth d) (tabWidth d)
abbrev upTable (d : Dimensions (.up e)) := Unsigned.right (srcWidth d) (tabWidth d)

def rnsModUp (d : Dimensions (.up e)) :=
  Unsigned.twoInputs ⟨"RnsModUp",by decide⟩ (outWidth d)
    (Gates.result d (.port d.cols (upTable d)) (upSource d) (.constant _ 0))

def upData (d : Dimensions (.up e)) (x : Env (upPorts d)) : Data :=
  ⟨Unsigned.wordAt (n := (srcWidth d).n) (x.get .here).data,
   Unsigned.wordAt (BitVec.ofNat (64*d.quadLen) 0)⟩

def rnsModUpGPU (d : Dimensions (.up e)) : Kernel 2 (upPorts d) [.uint (outWidth d)] :=
  operation d (fun x => loadTable d (x.get (.prev .here)).data) (upData d)

theorem rnsModUp_table (d : Dimensions (.up e)) (x : Env (upPorts d))
    (ht : RuntimeTable.Valid 49168 d.cols (Unsigned.wordAt (n := (tabWidth d).n)
      (x.get (.prev .here)).data)) :
    ((rnsModUpGPU d).call x).inputs 1 = buffer (n := d.tabLen) (x.get (.prev .here)).data :=
  table_bytes d _ ht (upData d x)

theorem up_correct (d : Dimensions (.up e))
    (dec : PTX.decodePtx (image (.up e)) = some (program (.up e))) (h : d.Fits) :
    (rnsModUpGPU d).Correct (rnsModUp d) .interleaved := by
  refine ⟨realized dec h,rfl,?_⟩
  intro x _
  let z : (Unsigned.binary (srcWidth d) (tabWidth d)).Input :=
    ((x.get .here).data,(x.get (.prev .here)).data)
  have eq := Gates.result_bits (table_agrees (d := d) (upTable d) z) (upSource d) (.constant _ 0)
  unfold Gates.inputs at eq
  rw [Word.bits_constant] at eq
  exact congrArg (fun a => Bundle.cons (Val.mk (t := .uint (outWidth d)) a) .nil) eq

abbrev downPorts (d : Dimensions (.down add)) :=
  [Ty.uint (srcWidth d),Ty.uint (tabWidth d),Ty.uint (quadWidth d)]
abbrev downSource (d : Dimensions (.down add)) :=
  Unsigned.first (srcWidth d) (tabWidth d) (quadWidth d)
abbrev downTable (d : Dimensions (.down add)) :=
  Unsigned.second (srcWidth d) (tabWidth d) (quadWidth d)
abbrev downBase (d : Dimensions (.down add)) :=
  Unsigned.third (srcWidth d) (tabWidth d) (quadWidth d)

/-- All three ports stay allocated even if the add flag is off. -/
def rnsModDown (d : Dimensions (.down add)) :=
  Unsigned.threeInputs ⟨"RnsModDown",by decide⟩ (outWidth d)
    (Gates.result d (.port d.cols (downTable d)) (downSource d) (downBase d))

def downData (d : Dimensions (.down add)) (x : Env (downPorts d)) : Data :=
  ⟨Unsigned.wordAt (n := (srcWidth d).n) (x.get .here).data,
   Unsigned.wordAt (n := (quadWidth d).n) (x.get (.prev (.prev .here))).data⟩

def rnsModDownGPU (d : Dimensions (.down add)) : Kernel 3 (downPorts d) [.uint (outWidth d)] :=
  operation d (fun x => loadTable d (x.get (.prev .here)).data) (downData d)

theorem rnsModDown_table (d : Dimensions (.down add)) (x : Env (downPorts d))
    (ht : RuntimeTable.Valid 49168 d.cols (Unsigned.wordAt (n := (tabWidth d).n)
      (x.get (.prev .here)).data)) :
    ((rnsModDownGPU d).call x).inputs 1 = buffer (n := d.tabLen) (x.get (.prev .here)).data :=
  table_bytes d _ ht (downData d x)

theorem down_correct (d : Dimensions (.down add))
    (dec : PTX.decodePtx (image (.down add)) = some (program (.down add))) (h : d.Fits) :
    (rnsModDownGPU d).Correct (rnsModDown d) .interleaved := by
  refine ⟨realized dec h,rfl,?_⟩
  intro x _
  let z : (Unsigned.ternary (srcWidth d) (tabWidth d) (quadWidth d)).Input :=
    ((x.get .here).data,(x.get (.prev .here)).data,(x.get (.prev (.prev .here))).data)
  have eq := Gates.result_bits (table_agrees (d := d) (downTable d) z) (downSource d) (downBase d)
  exact congrArg (fun a => Bundle.cons (Val.mk (t := .uint (outWidth d)) a) .nil) eq

end SigabaNeo.Lattices.GPU.Switching
