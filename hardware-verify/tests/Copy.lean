import SigabaNeoHardware.X86.Store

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
def single (b : UInt8) : ByteArray := ⟨#[b]⟩

open X86Proofs (DataReadable DataWritable AddrMode memLoad) in
open X86.Machine (PhysicalMemory) in
theorem terminates (vs : Fin 1 → ByteArray) (hvs : ∀ i, (vs i).size = 1) (r : ByteArray)
    (hr : r.size = 0) : x86Semantics.Terminates prog none [] 1 1 vs aligns r
      sizes aligns 0 [] 0 (fun _ => single ((vs 0).data[0]'(by change 0 < (vs 0).size; rw [hvs]; decide))) := by
  refine ⟨rfl, ?_⟩
  intro L hL
  let c : Call 1 1 := ⟨prog, [], vs, r, sizes, 0, L⟩
  have sep : ∀ a, c.writable a → ¬ c.executable a := Call.writable_not_exec hL
  apply Call.correct_of_trace hL.stack_hi
  intro σ pm cpu tr ev mm dm sm ret s inv e res
  have image : L.imageBase + 8192 < 2^47 := hL.image_hi
  have hs := hL.stack_hi
  have inDesc : L.inViewsDescAddr + 1 * 16 < 2^47 := hL.inDesc_hi
  have outDesc : L.outViewsDescAddr + 1 * 16 < 2^47 := hL.outDesc_hi
  have size0 : (vs 0).size = 1 := hvs 0
  have inB : L.inAddrs 0 + (vs 0).size < 2^47 := (hL.in_bounds 0).2.1
  have outB : L.outAddrs 0 + 1 < 2^47 := (hL.out_bounds 0).2.1
  rw [size0] at inB
  have upper : L.imageBase + 4096 + 18 < 2^47 := by omega
  have p := Call.Cursor.start e res hs upper rfl
  -- MOV R10, [RSI]
  have rd1 : DataReadable s (AddrMode.reg64 6 s) 8 := by
    change DataReadable s (s.regValue .rsi) 8
    rw [e.rsi]
    change DataReadable s (addr L.inViewsDescAddr) 8
    apply res.readable (by decide) (by omega)
    intro i hi
    refine .inr (.inr (.inr (.inr (.inl ?_))))
    change inRange (L.inViewsDescAddr + i) L.inViewsDescAddr (1 * 16)
    unfold inRange
    omega
  obtain ⟨t1, q1, m1, v1, o1⟩ := Call.Cursor.pointer 6 2
    (tail := [0x4c,0x8b,0x1a, 0x41,0x8a,0x02, 0x41,0x88,0x03, 0xb8,0,0,0,0, 0xc3]) e p
    (by unfold AddrMode.Valid; decide) (by decide) (by decide) rd1
  have a1 : Call.Cursor.reg t1 10 = addr (L.inAddrs 0) := by
    have h := (e.input 0).1
    change memLoad s.external (addr L.inViewsDescAddr) 64 = addr (L.inAddrs 0) at h
    rw [← h, ← e.rsi]
    exact v1
  -- MOV R11, [RDX]
  have rdx : AddrMode.reg64 2 t1 = s.regValue .rdx := o1 2 (by decide)
  have rd2 : DataReadable t1 (AddrMode.reg64 2 t1) 8 := by
    rw [rdx, e.rdx]
    change DataReadable t1 (addr L.outViewsDescAddr) 8
    refine (res.readable (by decide) (by omega) fun i hi => ?_).of_external_eq m1
    refine .inr (.inr (.inr (.inr (.inr (.inl ?_)))))
    change inRange (L.outViewsDescAddr + i) L.outViewsDescAddr (1 * 16)
    unfold inRange
    omega
  obtain ⟨t2, q2, m2, v2, o2⟩ := Call.Cursor.pointer 2 3
    (tail := [0x41,0x8a,0x02, 0x41,0x88,0x03, 0xb8,0,0,0,0, 0xc3]) e q1
    (by unfold AddrMode.Valid; decide) (by decide) (by decide) rd2
  have a2 : Call.Cursor.reg t2 11 = addr (L.outAddrs 0) := by
    have h := (e.output 0).1
    change memLoad s.external (addr L.outViewsDescAddr) 64 = addr (L.outAddrs 0) at h
    rw [← h, ← e.rdx, ← rdx, ← m1]
    exact v2
  have a2' : Call.Cursor.reg t2 10 = addr (L.inAddrs 0) := (o2 10 (by decide)).trans a1
  -- MOV AL, [R10]
  have rd3 : DataReadable t2 (Call.Cursor.reg t2 10) 1 := by
    rw [a2']
    refine (res.readable (by decide) (by omega) fun i hi => ?_).of_external_eq (m2.trans m1)
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨0, ?_⟩))))))
    change inRange (L.inAddrs 0 + i) (L.inAddrs 0) (vs 0).size
    rw [size0]
    unfold inRange
    omega
  obtain ⟨t3, q3, m3, v3, k3⟩ := Call.Cursor.byteLoad e q2 rd3
  -- MOV [R11], AL
  have ext3 : t3.external = s.external := m3.trans (m2.trans m1)
  have outW : ∀ i < 1, c.writable (L.outAddrs 0 + i) := fun i hi =>
    .inl ⟨0, by change inRange (L.outAddrs 0 + i) (L.outAddrs 0) 1; unfold inRange; omega⟩
  have hw : c.writable (addr (L.outAddrs 0)).toNat := by
    rw [addr_nat (by omega)]
    simpa using outW 0 (by decide)
  have dst : Call.Cursor.reg t3 11 = addr (L.outAddrs 0) := k3.trans a2
  have w4 : DataWritable t3 (Call.Cursor.reg t3 11) 1 := by
    rw [dst]
    exact (res.writable (by decide) (by omega) outW).of_external_eq ext3
  obtain ⟨t4, q4, m4⟩ := Call.Cursor.byteStore e q3 w4
    (q3.store_code res sep (dst ▸ hw) _)
  have byte := (e.input 0).2.2 0 (by rw [size0]; decide)
  rw [show addr (L.inAddrs 0) + addr 0 = addr (L.inAddrs 0) from BitVec.add_zero _] at byte
  have val : UInt8.ofBitVec ((Call.Cursor.reg t3 0).setWidth 8) =
      (vs 0).data[0]'(by change 0 < (vs 0).size; rw [size0]; decide) := by
    rw [v3, m2, m1, a2', memLoad_byte byte]
    rfl
  have mem4 : t4.external = PhysicalMemory.write s.external (addr (L.outAddrs 0))
      ((vs 0).data[0]'(by change 0 < (vs 0).size; rw [size0]; decide)) := by
    rw [m4, val, ext3, dst]
  have inv4 : inv t4.external := mem4 ▸ res.keep _ _ _ res.initial hw
  have hd := hL.sys_disjoint.2.2 0
  have apartSp : ∀ i < 64 / 8, c.sp + BitVec.ofNat 64 i ≠ addr (L.outAddrs 0) := by
    intro i hi
    show addr (L.stackBase + stackReserveBytes - 8) + BitVec.ofNat 64 i ≠ addr (L.outAddrs 0)
    have h := hd (L.stackBase, stackReserveBytes) (by simp)
    change DisjointRange (L.outAddrs 0) 1 L.stackBase stackReserveBytes at h
    unfold DisjointRange stackReserveBytes at h
    unfold stackReserveBytes at hs
    apply addr_apart (by unfold stackReserveBytes; omega) (by omega)
    unfold stackReserveBytes
    omega
  have apartStatus : ∀ i < 32 / 8,
      addr L.statusAddr + BitVec.ofNat 64 i ≠ addr (L.outAddrs 0) := by
    intro i hi
    have h := hd (L.statusAddr, 4) (by simp)
    change DisjointRange (L.outAddrs 0) 1 L.statusAddr 4 at h
    unfold DisjointRange at h
    have := hL.status_hi
    apply addr_apart (by omega) (by omega)
    omega
  have slot : memLoad t4.external c.sp 64 = ret := by
    rw [mem4, memLoad_write_apart (res.other _ _ _) apartSp]
    exact e.slot
  obtain ⟨t, trace, ht, sysv, user, result⟩ := q4.zeroReturn e slot (res.stackAt inv4 hs) res.target
  have ext := ht.trans mem4
  refine ⟨t, trace, ht ▸ inv4, sysv, user, result, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht]
    exact slot
  · rw [ext, memLoad_write_apart (res.other _ _ _) apartStatus]
    exact e.status
  · intro j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine ⟨rfl, fun k hk => ?_⟩
    obtain rfl : k = 0 := by change k < 1 at hk; omega
    rw [ext, show addr (L.outAddrs 0) + addr 0 = addr (L.outAddrs 0) from BitVec.add_zero _]
    exact res.same _ _ _ res.initial hw
  · exact ht ▸ res.present _ inv4
  · intro a ha
    rw [ext]
    exact res.other _ _ _ _ fun h => ha (h ▸ hw)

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
