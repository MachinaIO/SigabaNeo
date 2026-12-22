import PE.ExpLUT.Practical.IR.SetupRows
import PE.ExpLUT.Practical.IR.EncryptionReads
import PE.ExpLUT.Practical.IR.KeyReads

/-! The actual interpreter reads only the positions owned by each operation. Replacing every other bit by zero preserves the observation. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

variable {w v : List Bool}

theorem local_read (c : Config p) (o : Op) (h : Owned p c.sampling o w v)
    (x : Value p o.dom) :
    interpret c w o x = interpret c v o x := by
  cases o with
  | trap => exact trap_same h
  | left => exact left_same h
  | lift => exact lift_same c.fit h x.1 x.2
  | message => exact message_same h
  | initial => exact initial_same h
  | helpers => exact helper_same h
  | top => exact top_same h
  | compact => exact compact_same c.fit h
  | publicKey => rfl
  | admission => rfl
  | evalPK => rfl
  | extension => exact ext_same h
  | targets => rfl
  | samplePre => exact sample_same c h x
  | cutoff => rfl
  | ternary => exact secret_same h
  | errA => exact errA_same h
  | errMsg => exact errMsg_same h
  | errInit => exact errInit_same h
  | errH => exact errH_same h
  | errTop => exact errTop_same h
  | errCompact => exact errCompact_same h
  | encrypt => rfl
  | companion => rfl
  | evalCT => rfl
  | extendCT => rfl
  | inner => rfl
  | decode => rfl

/-- An interpreter with separate copies of the tape can ignore all
positions owned by other nodes. This holds even on malformed tapes,
aborts and data-dependent retry paths. -/
theorem separate_tapes (c : Config p) (g : Design) (st : ExpLUTIR.Stage)
    (input : Value p st.input) (tapes : Op → List Bool)
    (ok : ∀ op ∈ (g st).ops, Owned p c.sampling op w (tapes op)) :
    call (s:=st) (fun o => interpret c (tapes o) o) (g st) input =
      call (s:=st) (interpret c w) (g st) input := by
  apply Graph.congr
  intro op ho x
  exact (local_read c op (ok op ho) x).symm

def isolate (c : Config p) (w : List Bool) (o : Op) :=
  List.ofFn fun j : Fin w.length =>
    if (o.owner.bind (fun st => owner p c.sampling st j.val)) = some o then w[j] else false

theorem isolated (c : Config p) (o : Op) (w : List Bool) :
    Owned p c.sampling o w (isolate c w o) := by
  intro st i hi
  simp only [isolate,List.getElem?_ofFn,site_correct hi,Option.bind_some,hi,↓reduceIte]
  split
  next h => exact List.getElem?_eq_getElem h
  next h => exact List.getElem?_eq_none (by omega)

theorem masked (c : Config p) (g : Design) (st : ExpLUTIR.Stage)
    (input : Value p st.input) (w : List Bool) :
    call (s:=st) (fun o => interpret c (isolate c w o) o) (g st) input =
      call (s:=st) (interpret c w) (g st) input :=
  separate_tapes c g st input _ fun op _ => isolated c op w

end
end AdvancedEncryption.ExpLUT.Practical.IR
