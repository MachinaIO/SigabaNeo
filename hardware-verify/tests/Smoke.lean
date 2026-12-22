import SigabaNeoHardware.X86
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
  intro L hL sp ret _ hret initial flags mem hm regs state
  have hi : L.imageBase + 8192 < 2 ^ 47 := hL.image_hi
  have hs := hL.stack_hi
  have spNat : sp.toNat = L.stackBase + stackReserveBytes - 8 := by
    dsimp [sp, UInt64.toNat_ofNat']
    apply Nat.mod_eq_of_lt
    omega
  have spOk : inRange sp.toNat L.stackBase stackReserveBytes := by
    rw [spNat]; unfold inRange stackReserveBytes; omega
  have spEnd : inRange (sp.toNat + 7) L.stackBase stackReserveBytes := by
    rw [spNat]; unfold inRange stackReserveBytes; omega
  have slot : readMemLE mem sp 8 = ret := hm.2.2.2.2.2.2.2
  have status : readMemLE mem (UInt64.ofNat L.statusAddr) 4 = 0 := hm.2.2.2.2.2.2.1
  let mid : X86State := ⟨updateReg regs .s32 .rax 0, state.rip + 5, flags, mem⟩
  let last : X86State := ⟨updateReg mid.regs .s64 .rsp (sp + 8), ret, flags, mem⟩
  have rip0 : state.rip.toNat = L.imageBase + 4096 := by
    change (UInt64.ofNat (L.imageBase + 4096)).toNat = _
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have rip5 : mid.rip.toNat = L.imageBase + 4096 + 5 := by
    change (state.rip + 5).toNat = _
    rw [UInt64.toNat_add, rip0]
    change (_ + 5) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
  have notRet (s : X86State) (h : inRange s.rip.toNat (L.imageBase + 4096) 6) :
      s.rip ≠ ret := fun he => hret (.inr (.inl (he ▸ h)))
  have mov : decodeInstr code 0 = some (.mov .s32 (.reg .rax) (.imm 0), 5) := by rfl
  have retOp : decodeInstr code 5 = some (.ret, 1) := by rfl
  have same (s t : X86State) (a : s.regs = t.regs) (b : s.rip = t.rip)
      (c : s.flags = t.flags) (d : s.mem = t.mem) : s = t := by
    cases s; cases t; exact X86State.mk.injEq .. |>.mpr ⟨a,b,c,d⟩
  have step1 (s : X86State) :
      X86Step program 0 (fun i => (Fin.elim0 i : ByteArray).size) Fin.elim0 0 r.size L state s ↔ s = mid := by
    unfold X86Step
    have off : state.rip.toNat - (L.imageBase + 4096) = 0 := by omega
    have hsp : inRange (state.regs .rsp).toNat L.stackBase stackReserveBytes := spOk
    have hd : decodeInstr program.text (state.rip.toNat - (L.imageBase + program.textOffset)) =
        some (.mov .s32 (.reg .rax) (.imm 0), 5) := by
      change decodeInstr code (state.rip.toNat - (L.imageBase + 4096)) = _
      rw [off, mov]
    constructor
    · rintro ⟨_, _, _, ins, len, dec, _, h⟩
      rw [hd] at dec
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj dec)
      change ∃ v : UInt64, v = maskSize .s32 0 ∧
        (s.regs = updateReg regs .s32 .rax v ∧ s.mem = mem) ∧
        s.rip = state.rip + 5 ∧ s.flags = flags at h
      obtain ⟨_, rfl, ⟨a,b⟩,c,d⟩ := h
      exact same _ _ a c d b
    · rintro rfl
      refine ⟨hsp, ?_, ?_, _, _, hd, ?_, ?_⟩
      · change L.imageBase + 4096 ≤ _; omega
      · change _ < L.imageBase + 4096 + 6; omega
      · change state.rip.toNat - (L.imageBase + 4096) + 5 ≤ 6; omega
      · exact ⟨0, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
  have step2 (s : X86State) :
      X86Step program 0 (fun i => (Fin.elim0 i : ByteArray).size) Fin.elim0 0 r.size L mid s ↔ s = last := by
    unfold X86Step
    have off : mid.rip.toNat - (L.imageBase + 4096) = 5 := by omega
    have hsp : mid.regs .rsp = sp := rfl
    have hd : decodeInstr program.text (mid.rip.toNat - (L.imageBase + program.textOffset)) =
        some (.ret, 1) := by
      change decodeInstr code (mid.rip.toNat - (L.imageBase + 4096)) = _
      rw [off, retOp]
    constructor
    · rintro ⟨_, _, _, ins, len, dec, _, h⟩
      rw [hd] at dec
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj dec)
      obtain ⟨_, _, _, a,b,c,d⟩ := h
      exact same _ _ a (c.trans slot) d b
    · rintro rfl
      refine ⟨spOk, ?_, ?_, _, _, hd, ?_, ?_⟩
      · change L.imageBase + 4096 ≤ _; omega
      · change _ < L.imageBase + 4096 + 6; omega
      · change mid.rip.toNat - (L.imageBase + 4096) + 1 ≤ 6; omega
      · refine ⟨?_, spOk, spEnd, rfl, rfl, slot.symm, rfl⟩
        intro k hk
        left; right; right; right
        rw [hsp, spNat]
        unfold inRange stackReserveBytes
        omega
  refine X86SafeExec.step_det (notRet state (by unfold inRange; omega))
    ((step1 mid).mpr rfl) (fun s => (step1 s).mp) ?_
  refine X86SafeExec.step_det (notRet mid (by unfold inRange; omega))
    ((step2 last).mpr rfl) (fun s => (step2 s).mp) ?_
  exact .done last rfl rfl slot rfl (by intro reg h; cases reg <;> simp [Reg64.isCalleeSaved] at h <;> rfl)
    (fun _ _ => rfl) status (fun i => i.elim0)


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
