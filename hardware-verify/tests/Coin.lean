import SigabaNeoHardware.X86.Transfers
open SigabaNeo.Hardware SigabaNeo.Hardware.X86
namespace Coin

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def code : ByteArray := ⟨#[0x41,0x0f,0xb6,0x00,0xb8, 0, 0, 0, 0, 0xc3]⟩
def art : BackendArtifact := ⟨.x86_64, "sample", buildImage code⟩
def program : X86Program :=
  ⟨"sample", 0, 4096, code, 8192, ⟨#[]⟩, 8192, by decide, by decide, by decide,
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
  coinBytes := 1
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
def params (_ : Unit) : List UInt64 := []
def launch (_ : Unit) : Option PtxLaunchConfig := none
theorem terminates (r : ByteArray) (hr : r.size = 1) :
    x86Semantics.Terminates program none [] 0 0 Fin.elim0 Fin.elim0 r
      Fin.elim0 Fin.elim0 0 [] 0 Fin.elim0 := by
  refine ⟨rfl, ?_⟩
  intro L hL
  apply Call.correct_of_trace hL.stack_hi
  intro σ pm cpu tr ev mm dm sm ret s inv e resources
  have image : L.imageBase + 8192 < 2^47 := hL.image_hi
  have upper : L.imageBase + 4096 + 10 < 2^47 := by omega
  have p := Call.Cursor.start e resources hL.stack_hi upper rfl
  have read : X86Proofs.DataReadable s (s.regValue .r8) 1 := by
    rw [e.r8]
    apply resources.readable (by decide)
    · have h := hL.coins_hi
      rw [hr] at h
      exact h.le
    · intro i hi
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))
      change inRange (L.coinsAddr + i) L.coinsAddr r.size
      unfold inRange
      omega
  obtain ⟨t,q,mem⟩ := Call.Cursor.coin (tail := [0xb8,0,0,0,0,0xc3]) e p read
  exact Call.readOnlyReturn e resources hL.stack_hi q mem

def valid (_ : Unit) := True

theorem uniqueEnc (p : Unit) (_ : valid p) : Function.Injective (enc p) :=
  fun _ _ _ => Subsingleton.elim _ _

theorem safe (p : Unit) : RawMemSafe x86Semantics program none [] (abi p) := by
  intro vs r _ hr
  have h : vs = Fin.elim0 := funext fun i => i.elim0
  subst vs
  exact ⟨0, Fin.elim0, .inl rfl, terminates r hr⟩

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
  refine ⟨fun _ => .ok (), fun r hr => ⟨0, Fin.elim0, terminates r hr,
    .inl ⟨rfl, (), rfl, rfl⟩⟩, ?_⟩
  change (uniformCoinBytes 1).map (Function.const ByteArray []) = (tm p).run []
  rw [runs]
  exact PMF.map_const _ _

def profile : AuthorizedProfile (In := fun _ => Unit) (Out := fun _ => Unit)
    valid abi params launch :=
  .exact ⟨0,0,[],[],[],[],[],[],0,1,none⟩ () trivial ⟨()⟩ (by
    simp [MatchesExactSpec, abi, params, launch])

def concrete : OpcodeAuditCert := ⟨[
  { opId := "sample", backend := .x86_64, kind := .rand, equivTheorem := ``rand,
    profiles := [``profile], specKeyIndex := some 1 }]⟩
end Coin
