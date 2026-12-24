import SigabaNeoHardware.X86.Leaf
open SigabaNeo.Hardware SigabaNeo.Hardware.X86
namespace Smoke

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def code : ByteArray := ⟨#[0xb8, 0, 0, 0, 0, 0xc3]⟩
def art : BackendArtifact := ⟨.x86_64, "zero", buildImage code⟩
def program : X86Program :=
  ⟨"zero", 0, 4096, code, 8192, ⟨#[]⟩, 8192, by decide, by decide, by decide,
    by decide, by decide⟩

theorem decoded : decodeImage art = some program := by rfl

def tm (_ : Unit) : SigabaNeo.Machine 0 where
  tapes := 0
  states := 1
  time := 0
  machine := {
    initial := 0
    tr := fun _ _ _ _ _ =>
      .step ⟨0, fun _ => (none, 0), none, none⟩ (fun _ => none) (fun _ => 0) }

theorem runs (p : Unit) : (tm p).run [] = PMF.pure [] := by rfl

def abi (_ : Unit) : AbiLayout Unit Unit where
  numInputs := 0
  numOutputs := 0
  paramCount := 0
  inSizes := Fin.elim0
  outSizes := Fin.elim0
  inAligns := Fin.elim0
  outAligns := Fin.elim0
  scratchBytes := 0
  coinBytes := 0
  aligns_valid := ⟨fun i => i.elim0, fun i => i.elim0⟩
  aliases_compat := by simp
  footprint_fits := by simp
  encodeIn := fun _ => Fin.elim0
  encodeIn_len := fun _ i => i.elim0
  encodeIn_inj := fun _ _ _ => Subsingleton.elim _ _
  encodeOut := fun _ => Fin.elim0
  encodeOut_len := fun _ i => i.elim0
  decodeVal := fun _ => some ()
  decode_encode := fun _ => rfl

def enc (_ _ : Unit) : List Bool := []
def fits (_ : Unit) := False
def params (_ : Unit) : List UInt64 := []
def launch (_ : Unit) : Option PtxLaunchConfig := none
theorem inj (p : Unit) (_ : fits p) : Function.Injective (enc p) :=
  fun _ _ _ => Subsingleton.elim _ _

theorem symbolic : DetEquiv (In := fun _ => Unit) (Out := fun _ => Unit)
    x86Semantics fits tm enc enc inj inj abi params launch art :=
  ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, program, decoded,
    fun _ h => h.elim⟩

def cert : OpcodeAuditCert := ⟨[{
  opId := "zero", backend := .x86_64, kind := .det, equivTheorem := ``symbolic
}]⟩



theorem terminates (r : ByteArray) :
    x86Semantics.Terminates program none [] 0 0 Fin.elim0 Fin.elim0 r
      Fin.elim0 Fin.elim0 0 [] 0 Fin.elim0 := by
  refine ⟨rfl, ?_⟩
  intro L hL
  apply Call.correct_of_trace hL.stack_hi
  intro σ pm cpu tr ev mm dm sm ret s inv e r
  have image : L.imageBase + 8192 < 2^47 := hL.image_hi
  have upper : L.imageBase + 4096 + 6 < 2^47 := by omega
  exact Call.readOnlyReturn e r hL.stack_hi (Call.Cursor.start e r hL.stack_hi upper rfl) rfl

def valid (_ : Unit) := True

theorem uniqueEnc (p : Unit) (_ : valid p) : Function.Injective (enc p) :=
  fun _ _ _ => Subsingleton.elim _ _

theorem safe (p : Unit) : RawMemSafe x86Semantics program none [] (abi p) := by
  intro vs r _ _
  have h : vs = Fin.elim0 := funext fun i => i.elim0
  subst vs
  exact ⟨0, Fin.elim0, .inl rfl, terminates r⟩

theorem det : DetEquiv (In := fun _ => Unit) (Out := fun _ => Unit)
    x86Semantics valid tm enc enc uniqueEnc uniqueEnc abi params launch art :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, program, decoded,
    fun p _ => ⟨safe p, fun _ => ⟨Fin.elim0, (), terminates _, rfl, runs p⟩⟩⟩

def result (_ : Unit) (o : OpcodeOutcome Unit) : List Bool :=
  match o.toOption with
  | some _ => []
  | none => [true]

theorem resultInj (p : Unit) (_ : valid p) : Function.Injective (result p) := by
  intro a b
  cases a <;> cases b <;> simp [result, OpcodeOutcome.toOption]

theorem rand : RandEquiv (In := fun _ => Unit) (Out := fun _ => Unit)
    x86Semantics valid tm enc result uniqueEnc resultInj abi params launch art := by
  refine ⟨fun _ _ => rfl, program, decoded, fun p _ => ⟨safe p, fun _ => ?_⟩⟩
  refine ⟨fun _ => .ok (), fun r _ => ⟨0, Fin.elim0, terminates r,
    .inl ⟨rfl, (), rfl, rfl⟩⟩, ?_⟩
  change (uniformCoinBytes 0).map (Function.const ByteArray []) = (tm p).run []
  rw [runs]
  exact PMF.map_const _ _

def profile : AuthorizedProfile (In := fun _ => Unit) (Out := fun _ => Unit)
    valid abi params launch :=
  .exact ⟨0,0,[],[],[],[],[],[],0,0,none⟩ () trivial ⟨()⟩ (by
    simp [MatchesExactSpec, abi, params, launch])

def concrete : OpcodeAuditCert := ⟨[
  { opId := "zero", backend := .x86_64, kind := .det, equivTheorem := ``det,
    profiles := [``profile], specKeyIndex := some 0 },
  { opId := "sample", backend := .x86_64, kind := .rand, equivTheorem := ``rand,
    profiles := [``profile], specKeyIndex := some 1 }]⟩
end Smoke
