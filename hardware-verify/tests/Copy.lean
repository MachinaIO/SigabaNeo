import SigabaNeoHardware.X86

open SigabaNeo.Hardware SigabaNeo.Hardware.X86
namespace CopyByte
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

-- Load both view pointers, copy a byte, clear eax and return.
def code : ByteArray := ⟨#[0x4c,0x8b,0x16, 0x4c,0x8b,0x1a, 0x41,0x8a,0x02,
  0x41,0x88,0x03, 0xb8,0,0,0,0, 0xc3]⟩
def artifact : BackendArtifact := ⟨.x86_64, "copy", buildImage code⟩
def prog : X86Program :=
  ⟨"copy", 0, 4096, code, 8192, ⟨#[]⟩, 8192, by decide, by decide, by decide,
    by decide, by decide⟩
theorem decoded : decodeImage artifact = some prog := by rfl

def sizes (_ : Fin 1) := 1
def aligns (_ : Fin 1) := 8
def ptr (r : Reg64) : MemOp := ⟨some r,none,0,false⟩
def store (m : UInt64 → UInt8) (a v : UInt64) := writeMemLE m a v 1

theorem other (m : UInt64 → UInt8) (a v b : UInt64) (h : b ≠ a) :
    store m a v b = m b := by simp [store, writeMemLE, h]

theorem keep (m : UInt64 → UInt8) (a v b : UInt64) (n : ℕ)
    (hi : b.toNat + n < 2 ^ 64) (h : ¬ inRange a.toNat b.toNat n) :
    readMemLE (store m a v) b n = readMemLE m b n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    have hb : b ≠ a := by unfold inRange at h; intro he; subst b; omega
    have next : (b + 1).toNat = b.toNat + 1 := by
      rw [UInt64.toNat_add]
      change (_ + 1) % 2 ^ 64 = _
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [readMemLE, readMemLE, other _ _ _ _ hb, ih]
    · omega
    · unfold inRange at *; omega

theorem equalState (s t : X86State) (a : s.regs = t.regs) (b : s.rip = t.rip)
    (c : s.flags = t.flags) (d : s.mem = t.mem) : s = t := by
  cases s; cases t; exact X86State.mk.injEq .. |>.mpr ⟨a,b,c,d⟩

section
variable {L : X86MemLayout 1 1} {s t : X86State} {off len : ℕ}
    {size : OpSize} {dst src : Operand} {v : UInt64}

theorem moveStep
    (sp : inRange (s.regs .rsp).toNat L.stackBase stackReserveBytes)
    (pc : s.rip.toNat = L.imageBase + 4096 + off)
    (endPc : off + len ≤ 18) (pos : 0 < len)
    (dec : decodeInstr code off = some (.mov size dst src, len))
    (rd : ∀ x, readOperand prog 0 sizes sizes 0 0 L s (s.rip + UInt64.ofNat len)
      size src x ↔ x = v)
    (wr : ∀ rs m, writeOperand sizes 0 L s (s.rip + UInt64.ofNat len) size dst v rs m ↔
      rs = t.regs ∧ m = t.mem)
    (rip : t.rip = s.rip + UInt64.ofNat len) (flags : t.flags = s.flags) (u : X86State) :
    X86Step prog 0 sizes sizes 0 0 L s u ↔ u = t := by
  have hd : decodeInstr prog.text (s.rip.toNat - (L.imageBase + prog.textOffset)) =
      some (.mov size dst src, len) := by
    change decodeInstr code (s.rip.toNat - (L.imageBase + 4096)) = _
    rw [show s.rip.toNat - (L.imageBase + 4096) = off by omega, dec]
  constructor
  · rintro ⟨_, _, _, ins, n, h, _, step⟩
    rw [hd] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨x,hx,hw,hp,hf⟩ := step
    obtain rfl := (rd x).mp hx
    obtain ⟨a,b⟩ := (wr _ _).mp hw
    exact equalState u t a (hp.trans rip.symm) (hf.trans flags.symm) b
  · rintro rfl
    refine ⟨sp, ?_, ?_, _, _, hd, ?_, ?_⟩
    · change L.imageBase + 4096 ≤ _; omega
    · change _ < L.imageBase + 4096 + 18; omega
    · change s.rip.toNat - (L.imageBase + 4096) + len ≤ 18; omega
    · exact ⟨v, (rd v).mpr rfl, (wr _ _).mpr ⟨rfl,rfl⟩, rip, flags⟩
end

theorem loadPtr {L : X86MemLayout 1 1} {s : X86State} {r : Reg64}
    {a v next : UInt64} {sz : OpSize} (ha : s.regs r = a)
    (perm : canReadRange prog 0 sizes sizes 0 0 L a sz.bytes)
    (val : readMemLE s.mem a sz.bytes = v) (x : UInt64) :
    readOperand prog 0 sizes sizes 0 0 L s next sz (.mem (ptr r)) x ↔ x = v := by
  have e : evalMemAddr s next (ptr r) = a := by
    change s.regs r + 0 + 0 = a
    simp [ha]
  simp only [readOperand, e, perm, val, true_and]

theorem advance (x : UInt64) (n : ℕ) (hi : x.toNat + n < 2 ^ 64) :
    (x + UInt64.ofNat n).toNat = x.toNat + n := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt hi]

def single (b : UInt8) : ByteArray := ⟨#[b]⟩

theorem readback (m : UInt64 → UInt8) (a b init : UInt64) :
    let x := readMemLE m a 1
    let y := maskSize .s8 (updateReg (fun _ => init) .s8 .rax x .rax)
    readMemBytes (store m b y) b 1 = single (m a) := by
  simp only [readMemBytes, single, ByteArray.mk.injEq]
  apply Array.ext
  · simp
  · intro i hi _
    simp at hi
    obtain rfl : i = 0 := by omega
    simp [store, writeMemLE, maskSize, updateReg, readMemLE]
    apply UInt8.toBitVec_inj.mp
    simp only [UInt8.toBitVec_and, UInt8.toBitVec_or]
    change (init.toUInt8.toBitVec &&& 0 ||| (m a).toBitVec &&& BitVec.allOnes 8) &&&
      BitVec.allOnes 8 &&& BitVec.allOnes 8 = _
    simp only [BitVec.and_allOnes]
    simp

theorem terminates (vs : Fin 1 → ByteArray) (hvs : ∀ i, (vs i).size = 1) (r : ByteArray)
    (hr : r.size = 0) : x86Semantics.Terminates prog none [] 1 1 vs aligns r
      sizes aligns 0 [] 0 (fun _ => single ((vs 0).data[0]'(by change 0 < (vs 0).size; rw [hvs]; decide))) := by
  refine ⟨rfl, ?_⟩
  intro L hL sp ret _ hret initial flags mem hm regs s
  have eq : (fun i => (vs i).size) = sizes := funext hvs
  rw [eq, hr] at hL hret ⊢
  have hi : L.imageBase + 8192 < 2 ^ 47 := hL.image_hi
  have hs := hL.stack_hi
  have spNat : sp.toNat = L.stackBase + stackReserveBytes - 8 := by
    unfold sp; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have spOk : inRange sp.toNat L.stackBase stackReserveBytes := by
    rw [spNat]; unfold inRange stackReserveBytes; omega
  have spEnd : inRange (sp.toNat + 7) L.stackBase stackReserveBytes := by
    rw [spNat]; unfold inRange stackReserveBytes; omega
  let a := UInt64.ofNat (L.inAddrs 0)
  let b := UInt64.ofNat (L.outAddrs 0)
  have aNat : a.toNat = L.inAddrs 0 := by
    have hh := (hL.in_bounds 0).2.1
    unfold a; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have bNat : b.toNat = L.outAddrs 0 := by
    have hh := (hL.out_bounds 0).2.1
    unfold b; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have writable : isWritableAddr sizes 0 L b.toNat :=
    .inl ⟨0, by rw [bNat]; unfold inRange sizes; omega⟩
  let s1 : X86State := ⟨updateReg regs .s64 .r10 a, s.rip + 3, flags, mem⟩
  let s2 : X86State := ⟨updateReg s1.regs .s64 .r11 b, s1.rip + 3, flags, mem⟩
  let x := readMemLE mem a 1
  let s3 : X86State := ⟨updateReg s2.regs .s8 .rax x, s2.rip + 3, flags, mem⟩
  let y := maskSize .s8 (s3.regs .rax)
  let m := store mem b y
  let s4 : X86State := ⟨s3.regs, s3.rip + 3, flags, m⟩
  let s5 : X86State := ⟨updateReg s4.regs .s32 .rax 0, s4.rip + 5, flags, m⟩
  let last : X86State := ⟨updateReg s5.regs .s64 .rsp (sp + 8), ret, flags, m⟩
  have pc : s.rip.toNat = L.imageBase + 4096 + 0 := by
    change (UInt64.ofNat (L.imageBase + 4096)).toNat = _
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have pc1 : s1.rip.toNat = L.imageBase + 4096 + 3 :=
    (advance s.rip 3 (by omega)).trans (by omega)
  have pc2 : s2.rip.toNat = L.imageBase + 4096 + 6 :=
    (advance s1.rip 3 (by omega)).trans (by omega)
  have pc3 : s3.rip.toNat = L.imageBase + 4096 + 9 :=
    (advance s2.rip 3 (by omega)).trans (by omega)
  have pc4 : s4.rip.toNat = L.imageBase + 4096 + 12 :=
    (advance s3.rip 3 (by omega)).trans (by omega)
  have pc5 : s5.rip.toNat = L.imageBase + 4096 + 17 :=
    (advance s4.rip 5 (by omega)).trans (by omega)
  have d1 : decodeInstr code 0 = some (.mov .s64 (.reg .r10) (.mem (ptr .rsi)), 3) := by rfl
  have d2 : decodeInstr code 3 = some (.mov .s64 (.reg .r11) (.mem (ptr .rdx)), 3) := by rfl
  have d3 : decodeInstr code 6 = some (.mov .s8 (.reg .rax) (.mem (ptr .r10)), 3) := by rfl
  have d4 : decodeInstr code 9 = some (.mov .s8 (.mem (ptr .r11)) (.reg .rax), 3) := by rfl
  have d5 : decodeInstr code 12 = some (.mov .s32 (.reg .rax) (.imm 0), 5) := by rfl
  have rd1 : canReadRange prog 0 sizes sizes 0 0 L (UInt64.ofNat L.inViewsDescAddr) 8 := by
    intro k hk
    right; right; right; right; left
    have hh := hL.inDesc_hi
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    unfold inRange; omega
  have rd2 : canReadRange prog 0 sizes sizes 0 0 L (UInt64.ofNat L.outViewsDescAddr) 8 := by
    intro k hk
    right; right; right; right; right; left
    have hh := hL.outDesc_hi
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    unfold inRange; omega
  have rd3 : canReadRange prog 0 sizes sizes 0 0 L a 1 := by
    intro k hk
    right; right; right; right; right; right; right
    exact ⟨0, by rw [aNat]; unfold inRange sizes; omega⟩
  have wr : ∀ rs ms, writeOperand sizes 0 L s3 (s3.rip + 3) .s8 (.mem (ptr .r11)) y rs ms ↔
      rs = s4.regs ∧ ms = s4.mem := by
    intro rs ms
    have ha : evalMemAddr s3 (s3.rip + 3) (ptr .r11) = b := by
      change b + 0 + 0 = b; simp
    have ok : canWriteRange sizes 0 L b 1 := by
      intro k hk; obtain rfl : k = 0 := by omega
      exact writable
    simp only [writeOperand, ha]
    exact and_iff_right ok
  have step1 := moveStep (s := s) (t := s1) (L := L) (v := a)
    spOk pc (by decide) (by decide) d1
    (loadPtr (sz := .s64) rfl rd1 (hm.2.2.2.1 0).1) (fun _ _ => Iff.rfl) rfl rfl
  have step2 := moveStep (s := s1) (t := s2) (L := L) (v := b)
    spOk pc1 (by decide) (by decide) d2
    (loadPtr (sz := .s64) rfl rd2 (hm.2.2.2.2.1 0).1) (fun _ _ => Iff.rfl) rfl rfl
  have step3 := moveStep (s := s2) (t := s3) (L := L) (v := x)
    spOk pc2 (by decide) (by decide) d3
    (loadPtr (sz := .s8) rfl rd3 rfl) (fun _ _ => Iff.rfl) rfl rfl
  have step4 := moveStep (s := s3) (t := s4) (L := L) (v := y)
    spOk pc3 (by decide) (by decide) d4 (fun _ => Iff.rfl) wr rfl rfl
  have step5 := moveStep (s := s4) (t := s5) (L := L) (v := 0)
    spOk pc4 (by decide) (by decide) d5 (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) rfl rfl
  have retSlot : readMemLE m sp 8 = ret := by
    have hd := hL.sys_disjoint.2.2 0 (L.stackBase, stackReserveBytes) (by simp)
    refine (keep mem b y sp 8 (by omega) ?_).trans hm.2.2.2.2.2.2.2
    change DisjointRange (L.outAddrs 0) 1 L.stackBase stackReserveBytes at hd
    unfold DisjointRange stackReserveBytes at hd
    unfold inRange; unfold stackReserveBytes at spNat; omega
  have status : readMemLE m (UInt64.ofNat L.statusAddr) 4 = 0 := by
    have hd := hL.sys_disjoint.2.2 0 (L.statusAddr, 4) (by simp)
    have hh := hL.status_hi
    have hn : (UInt64.ofNat L.statusAddr).toNat = L.statusAddr := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    refine (keep mem b y _ 4 (by omega) ?_).trans hm.2.2.2.2.2.2.1
    change DisjointRange (L.outAddrs 0) 1 L.statusAddr 4 at hd
    unfold DisjointRange at hd
    unfold inRange; omega
  have step6 (s : X86State) :
      X86Step prog 0 sizes sizes 0 0 L s5 s ↔ s = last := by
    unfold X86Step
    have off : s5.rip.toNat - (L.imageBase + 4096) = 17 := by omega
    have hsp : s5.regs .rsp = sp := rfl
    have hd : decodeInstr prog.text (s5.rip.toNat - (L.imageBase + prog.textOffset)) =
        some (.ret, 1) := by
      change decodeInstr code (s5.rip.toNat - (L.imageBase + 4096)) = _
      rw [off]; rfl
    constructor
    · rintro ⟨_, _, _, ins, len, dec, _, h⟩
      rw [hd] at dec
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj dec)
      obtain ⟨_, _, _, a,b,c,d⟩ := h
      exact equalState _ _ a (c.trans retSlot) d b
    · rintro rfl
      refine ⟨spOk, ?_, ?_, _, _, hd, ?_, ?_⟩
      · change L.imageBase + 4096 ≤ _; omega
      · change _ < L.imageBase + 4096 + 18; omega
      · change s5.rip.toNat - (L.imageBase + 4096) + 1 ≤ 18; omega
      · refine ⟨?_, spOk, spEnd, rfl, rfl, retSlot.symm, rfl⟩
        intro k hk
        left; right; right; right
        rw [hsp, spNat]
        unfold inRange stackReserveBytes
        omega
  have notRet (u : X86State) (h : inRange u.rip.toNat (L.imageBase + 4096) 18) :
      u.rip ≠ ret := fun he => hret (.inr (.inl (he ▸ h)))
  refine X86SafeExec.step_det (s₁ := s1) ?_
    ((step1 _).mpr rfl) (fun u => (step1 u).mp) ?_
  · apply notRet; unfold inRange; omega
  refine X86SafeExec.step_det (s₁ := s2) ?_
    ((step2 _).mpr rfl) (fun u => (step2 u).mp) ?_
  · apply notRet; unfold inRange; omega
  refine X86SafeExec.step_det (s₁ := s3) ?_
    ((step3 _).mpr rfl) (fun u => (step3 u).mp) ?_
  · apply notRet; unfold inRange; omega
  refine X86SafeExec.step_det (s₁ := s4) ?_
    ((step4 _).mpr rfl) (fun u => (step4 u).mp) ?_
  · apply notRet; unfold inRange; omega
  refine X86SafeExec.step_det (s₁ := s5) ?_
    ((step5 _).mpr rfl) (fun u => (step5 u).mp) ?_
  · apply notRet; unfold inRange; omega
  refine X86SafeExec.step_det (s₁ := last) ?_
    ((step6 _).mpr rfl) (fun u => (step6 u).mp) ?_
  · apply notRet; unfold inRange; omega
  refine .done last rfl rfl retSlot rfl ?_ ?_ status ?_
  · intro reg h; cases reg <;> simp [Reg64.isCalleeSaved] at h <;> rfl
  · intro z hz
    exact other _ _ _ _ (fun h => hz (h.symm ▸ writable))
  · intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have hm0 := (hm.2.2.2.1 0).2.2 0 (by rw [hvs]; decide)
    exact (readback mem a b (s2.regs .rax)).trans (congrArg single hm0)

def abi (_ : Unit) : AbiLayout Unit Unit where
  numInputs := 1
  numOutputs := 1
  paramCount := 0
  inSizes := sizes
  outSizes := sizes
  inAligns := aligns
  outAligns := aligns
  scratchBytes := 0
  coinBytes := 0
  aligns_valid := by
    have h : isPowerOfTwoProp 8 := ⟨3,rfl⟩
    simp [aligns,h]
  aliases_compat := by simp
  footprint_fits := by simp [sizes, aligns]
  encodeIn := fun _ _ => single 42
  encodeIn_len := fun _ _ => rfl
  encodeIn_inj := fun _ _ _ => Subsingleton.elim _ _
  encodeOut := fun _ _ => single 42
  encodeOut_len := fun _ _ => rfl
  decodeVal := fun vs => if vs 0 = single 42 then some () else none
  decode_encode := by simp

def tm (_ : Unit) : SigabaNeo.Machine 0 where
  tapes := 0
  states := 1
  time := 0
  machine := {
    initial := 0
    tr := fun _ _ _ _ _ =>
      .step ⟨0, fun _ => (none, 0), none, none⟩ (fun _ => none) (fun _ => 0) }

def valid (_ : Unit) := True
def enc (_ _ : Unit) : List Bool := []
def params (_ : Unit) : List UInt64 := []
def launch (_ : Unit) : Option PtxLaunchConfig := none
theorem inj (p : Unit) (_ : valid p) : Function.Injective (enc p) :=
  fun _ _ _ => Subsingleton.elim _ _

theorem det : DetEquiv (In := fun _ => Unit) (Out := fun _ => Unit)
    x86Semantics valid tm enc enc inj inj abi params launch artifact := by
  refine ⟨fun _ _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    prog, decoded, fun p _ => ⟨?_, ?_⟩⟩
  · intro vs r h hr
    exact ⟨0, _, .inl rfl, terminates vs h r hr⟩
  · intro x
    exact ⟨_, (), terminates ((abi p).encodeIn x) (fun _ => rfl) ByteArray.empty rfl,
      (abi p).decode_encode (), rfl⟩

def profile : AuthorizedProfile (In := fun _ => Unit) (Out := fun _ => Unit)
    valid abi params launch :=
  .exact ⟨1,1,[],[],[1],[1],[8],[8],0,0,none⟩ () trivial ⟨()⟩ (by
    simp [MatchesExactSpec, abi, params, launch, sizes, aligns])

def cert : OpcodeAuditCert := ⟨[{
  opId := "copy", backend := .x86_64, kind := .det, equivTheorem := ``det,
  profiles := [``profile] }]⟩
end CopyByte
