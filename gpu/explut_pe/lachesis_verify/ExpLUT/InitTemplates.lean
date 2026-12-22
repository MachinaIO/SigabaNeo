import ExpLUT.InitPublish
import ExpLUT.InitGuard

/-! Production PC and register maps. A range is checked against the decoded
instructions, including destination and source register numbers. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

def Mode.stop (a : Mode) := match a.task with
  | .setup => if a.wide then 9978 else 9495
  | .companion => if a.wide then 17186 else 14523
  | .enc => if a.wide then 24558 else 21180
  | .key => if a.wide then 21464 else 18845

def reversed (endReg : Nat) (j : Nat) := endReg-j
def cachedReg (q : Nat) (j : Nat) := q+5+5*j+j/16
def Mode.mix (a : Mode) : Mix :=
  let w := 32*a.L
  match a.task with
  | .setup => if a.wide then ⟨4079,0,7723,w,reversed 7722,16,true⟩
              else ⟨4781,0,8194,w,reversed 8193,16,true⟩
  | .companion => if a.wide then ⟨13856,716800,13857,w,cachedReg 12722,12722,false⟩
                  else ⟨12541,185344,12542,w,cachedReg 11893,11893,false⟩
  | .enc => if a.wide then ⟨2738,0,2739,w,reversed 2737,16,true⟩
            else ⟨2642,0,2643,w,reversed 2641,16,true⟩
  | .key => ⟨0,0,0,0,id,0,false⟩

def Mode.cut (a : Mode) := match a.task with
  | .setup => if a.wide then 8620 else 8719
  | .companion => if a.wide then 15842 else 13755
  | .enc => if a.wide then 2756 else 2660
  | .key => if a.wide then 21350 else 18779

def keyPort (b : Bool) : Port := if b then ⟨18742,131768,(18517+·),112⟩
  else ⟨17230,18464,(17101+·),64⟩

def scaleAddr (idx base d step : Nat) : Code := [
  (none,.alu (.mulWide 32 true) d [.reg idx,.imm step]),
  (none,.alu (.add 64) (d+1) [.reg base,.reg d])]

def keyHead (b : Bool) :=
  if b then scaleAddr 18514 18510 18741 471424 else scaleAddr 21 17099 17229 55912

def Mode.lastStores (a : Mode) :=
  if a.task = .key then keyHead a.wide ++ (keyPort a.wide).stores 0 (keyPort a.wide).count
  else a.mix.fragment

def padPort (b : Bool) (ptr off first zreg : Nat) (reload : Bool) : Port :=
  let k := if b then 112 else 64
  ⟨ptr,off,(fun j => if j < k then first+5*j+(if reload then j/16 else 0) else zreg),2*k⟩

inductive Field where
  | message | half | helper | bottom
  deriving DecidableEq, Repr

def Field.port (b : Bool) (f : Field) : Port := match f with
  | .message => if b then padPort b 18 263424 6475 6358 true
                else padPort b 18 36864 5845 5776 true
  | .half => if b then padPort b 18 263424 7043 6358 true
             else padPort b 18 36864 6170 5776 true
  | .helper => if b then padPort b 15168 0 15173 14485 false
               else padPort b 13617 0 13622 13225 false
  | .bottom => if b then padPort b 21908 566272 21913 21228 false
               else padPort b 19586 136192 19591 19197 false

def Field.pc (b : Bool) (f : Field) := match f with
  | .message => if b then 7300 else 6331
  | .half => if b then 8093 else 6785
  | .helper => if b then 16852 else 14629
  | .bottom => if b then 24331 else 21049

def Field.code (b : Bool) (f : Field) := (f.port b).stores 0 (f.port b).count

def Segment (body : Code) (pc : Nat) (cs : Code) :=
  (body.drop pc).take cs.length = cs

structure Template (a : Mode) (body : Code) : Prop where
  guard : a.Matches body a.stop
  last : Segment body a.cut a.lastStores
  terminal : a.task ≠ .enc → body.drop (a.cut+a.lastStores.length) = [(none,.exit),(none,.exit)]
  extra : a.task = .enc → ∀ f : Field, Segment body (f.pc a.wide) (f.code a.wide)

theorem Segment.split {body : Code} {pc : Nat} {cs : Code} (h : Segment body pc cs) :
    body.drop pc = cs ++ body.drop (pc+cs.length) := by
  have eq := List.take_append_drop cs.length (body.drop pc)
  rw [show (body.drop pc).take cs.length = cs from h,List.drop_drop] at eq
  exact eq.symm

theorem Template.tail {a : Mode} {body : Code} (h : Template a body) (op : a.task ≠ .enc) :
    body.drop a.cut = a.lastStores ++ [(none,.exit),(none,.exit)] := by
  rw [h.last.split,h.terminal op]

theorem Mode.safe (a : Mode) (ne : a.task ≠ .key) : a.mix.Safe := by
  rcases a with ⟨t,b⟩
  cases t <;> cases b <;>
    simp [mix,Mix.Safe,Mix.modulus,reversed,cachedReg,L] at * <;>
    (try constructor) <;> intros <;> omega

theorem Mode.count (a : Mode) (ne : a.task ≠ .key) : a.mix.count = 32*a.L := by
  rcases a with ⟨t,b⟩; cases t <;> cases b <;> first | rfl | contradiction

end ExpLUT.InitPTX
