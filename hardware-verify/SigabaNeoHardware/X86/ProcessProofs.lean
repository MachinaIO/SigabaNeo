import SigabaNeoHardware.X86.Process
import X86Proofs.Step.StackModel

/-!
# Discharging the lean-x86-proofs machine interface

The instruction lemmas are polymorphic over memory. This module proves their
fetch, load, store, and stack hypotheses for the byte-checked process, without
any assumption on a particular kernel, its operands, or the oracle stream.
-/

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

namespace SigabaNeo.Hardware.X86.Process

set_option backward.isDefEq.lazyWhnfCore false

theorem read_write_other (m : Process) (a x : Addr) (v : UInt8) (hne : x ≠ a) :
    read (write m a v) x = read m x := by
  simp [read, write, hne]

theorem read_present (m : Process) (a : Addr) :
    (read m a).isSome ↔ (m.rights a).read := by
  simp [read]

theorem allowed_iff {k : Memory_Access_Type} {m : Process} {a : Addr} {n : Nat} :
    allowed k m a n ↔ ∀ i < n, permits k (m.rights (a + addr i)) := by
  simp [allowed]

theorem permits_read {k : Memory_Access_Type} {r : Rights} (h : permits k r) :
    r.read := (Bool.and_eq_true _ _ |>.mp h).1

instance layout : MemoryLayout Process where
  limit := 2 ^ 47
  limit_le := by decide
  limit_room := by decide
  CodeByte m a v := read m a = some v ∧ permits .Memory_Execute (m.rights a)
  write_present m a x v h :=
    (read_present _ _).mpr ((read_present m x).mp h)
  Cell := Addr
  cellByte := read
  Touches _ p a := p a
  Grows m m' := m'.rights = m.rights
  grows_refl _ := rfl
  grows_trans h k := k.trans h
  touches_of_grows _ _ _ h := h
  touches_mono hp h := hp _ h
  grows_write _ _ _ := rfl
  cellByte_write m a v x h := read_write_other m a x v h
  touches_empty h := h
  codeByte_of_cells {_ _ a _} h hg hb := ⟨(hg a rfl).trans hb.1, by rw [h]; exact hb.2⟩

variable [b : Bindings]

/-- The controls the process consults. There is no page-table assumption. -/
structure Controls (s : X86.State Process) : Prop where
  user : s.CPL = 3
  cs : s.CS = userCodeSegment
  ss : s.SS = userStackSegment
  ds : s.DS = {userStackSegment with is_stack := some false}
  cr0 : Prelude.SupportedIntegerCR0 s.CR0
  cr4 : Prelude.SupportedIntegerCR4 s.CR4
  efer : Prelude.SupportedIntegerEFER s.IA32_EFER
  debug : Prelude.DR7.BreakpointsDisabled s.DR7
  lam : Prelude.ReportsCPUFeature b.processor s CPUID_LAM_Encoding false
  lass : Prelude.ReportsCPUFeature b.processor s CPUID_LASS_Encoding false
  smrr : Prelude.SMRRUnblocked b s

variable {s t : X86.State Process}

theorem Controls.of_cpu (h : Prelude.SupportedIntegerCPU b.processor s)
    (user : s.CPL = 3) (smrr : Prelude.SMRRUnblocked b s) : Controls s :=
  ⟨user, h.cs, h.ss, h.ds, h.cr0, h.cr4, h.efer, h.debug, h.lam, h.lass, smrr⟩

theorem Controls.transfer (h : Controls s) (eq : fixedPart t = fixedPart s) : Controls t := by
  have same := SameControls.of_fixedPart eq
  refine ⟨(congrArg (·.CPL) eq).trans h.user, (congrArg (·.CS) eq).trans h.cs,
    (congrArg (·.SS) eq).trans h.ss, (congrArg (·.DS) eq).trans h.ds, ?_, ?_, ?_, ?_,
    reportsCPUFeature_of_sameControls same h.lam, reportsCPUFeature_of_sameControls same h.lass,
    smrrUnblocked_of_sameControls same h.smrr⟩
  · rw [same.cr0]; exact h.cr0
  · rw [same.cr4]; exact h.cr4
  · rw [show t.IA32_EFER = s.IA32_EFER from congrArg (·.IA32_EFER) eq]; exact h.efer
  · rw [show t.DR7 = s.DR7 from congrArg (·.DR7) eq]; exact h.debug

theorem Controls.flat (h : Controls s) : FlatCode64 s.CS :=
  h.cs ▸ flatCode64_userCodeSegment

omit b in
private theorem canonicalPosition (a : Addr) (h : a.toNat < 2 ^ 47) :
    Is_Canonical_Wrt_Position a 48 = .ok true := by
  have zero (i n : Nat) (hi : 47 ≤ i) : a.extractLsb' i n = 0 := by
    have small : a.toNat < 2 ^ i := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi)
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt small]
  change (if a.extractLsb' 47 1 == 0 then Except.ok (a.extractLsb' 48 16 == 0)
    else Except.ok (a.extractLsb' 48 16 == BitVec.allOnes 16)) = _
  rw [zero 47 1 (by decide), zero 48 16 (by decide)]
  rfl

theorem Controls.canonical (h : Controls s) (a : Addr) (n : Nat) (hn : 0 < n)
    (low : a.toNat + n ≤ 2 ^ 47) (ignore : Bool) :
    (Is_Canonical_Wrt_Paging_Mode a ((n : Int) * 8) ignore).run s = (.ok true, s) := by
  refine isCanonicalWrtPagingMode_run_of_position s a n
    (supportedIntegerCR0_extractLsb_pg h.cr0) (supportedIntegerCR4_extractLsb_pae h.cr4)
    (supportedIntegerCR4_extractLsb_la57 h.cr4) h.efer.lme (cpuidLAM_run_any s h.lam)
    hn (canonicalPosition a (by omega)) ?_ ignore
  apply canonicalPosition
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Controls.unaligned (h : Controls s) :
    Is_Alignment_Checking_Enabled.run s = (.ok false, s) := by
  change (Except.ok (((s.CPL == 3) && (s.CR0.extractLsb' 18 1 == 1)) &&
    (s.RFLAGS.extractLsb' 18 1 == 1)), s) = _
  rw [supportedIntegerCR0_extractLsb_am h.cr0]
  simp

theorem Controls.noLass (h : Controls s) (l : Address_Translation) :
    (Check_LASS_Violation l).run s = (.ok (), s) := by
  have feature : (CPUID_LASS (σ := Process)).run s = (.ok false, s) :=
    readCPUIDFeature_run h.lass
  unfold Check_LASS_Violation
  rw [specM_bind_run _ _ feature]
  rfl

omit b in
private theorem translate (s : X86.State Process) (l : Address_Translation)
    (k : Memory_Access_Type) (n : Nat) (hn : l.num_bytes = n) (pos : 0 < n)
    (size : n ≤ 4096) (shadow : l.is_shadow_stack_access = false)
    (supervisor : l.is_implicit_supervisor_mode_access = false) (user : l.translation_cpl = 3)
    (low : l.linear_address.toNat + n ≤ 2 ^ 47)
    (access : allowed k s.external l.linear_address n) :
    (Translate_Linear_To_Physical.interpreted l k).run s = (.ok (physical l k), s) := by
  have good : check s.external l k := by
    simp [check, hn, shadow, supervisor, user, pos, low, access]
    omega
  change (if check s.external l k then _ else _) = _
  rw [ite_eq_left good]

omit b in
private theorem identityAccess (l : Address_Translation) (k : Memory_Access_Type) (n : Nat)
    (user : l.translation_cpl = 3) :
    IdentityAccess (physical l k) l.linear_address n := by
  refine ⟨?_, by simp [physical], fun _ => rfl, rfl⟩
  simp [physical, user]

private theorem fetchPhysical (s : X86.State Process) (l : Address_Translation) (byte : UInt8)
    (h : Controls s) (mem : read s.external l.linear_address = some byte) :
    (Physical_Mem_Fetch (physical l .Memory_Execute)).run s = (.ok byte.toBitVec, s) := by
  unfold Physical_Mem_Fetch X86.__Physical_Mem_Fetch
  apply specM_liftNoSourceException_run
  change (do
    let v ← Bindings.PhysicalAccess.readPhysicalByte l.linear_address
    pure v.toBitVec).run s = _
  exact (specM_bind_run _ _ (readPhysicalByte_run s h.smrr _ byte mem)).trans rfl

instance model : MemoryModel Process where
  toMemoryLayout := layout
  FetchReady := Controls
  ModelReady := Controls
  modelReady_of_fixedPart h eq _ := h.transfer eq
  modelReady_fetchReady h := h.transfer rfl
  fetchReady_afterFetches h _ := h.transfer rfl
  fetchReady_cs h := h.flat
  fetchReady_lma h := h.efer.lma
  fetchReady_cr0 h := h.cr0.toProtectedModePaging
  fetchSegment h := ⟨_, nullSegment_run _⟩
  fetchByte s k ip byte h low mem seg hseg := by
    rw [nullSegment_run] at hseg
    cases hseg
    let u := afterFetches s k
    let v := afterFetches s (k+1)
    have hv : Controls v := h.transfer rfl
    let segment := nullDataSegment s.CS
    let l := { (logicalAddressFromOracle u.oracle segment u.CPL ip).1 with
      num_bytes := ((8 / 8 : Nat) : Int) }
    let linear := accessLinear u segment ip ip 8
    have segOK := SegAccess.nullData s.CS (by rw [h.cs]; rfl) (by rw [h.cs]; rfl) ip
    obtain ⟨null, hn⟩ := segOK.null
    have small : ip.toNat + 1 ≤ 2^47 := low
    refine ⟨l, linear, physical linear .Memory_Execute, ?_, ?_, ?_, fetchPhysical v linear byte hv mem.1⟩
    · have next : {u with oracle := oracleSkip u.oracle 464} = v := by
        simp only [v, u, afterFetches, oracleSkip_oracleSkip, Nat.mul_succ]
      exact (createLogicalAddress_run u segment ip 8 (by decide)).trans (congrArg (_, ·) next)
    · exact translateLogicalToLinear_run_of_checks v l ip h.flat hv.efer.lma
        (segOK.linear v _ h.flat hv.efer.lma) segOK.system segOK.code null hn
        hv.unaligned hv.noLass (hv.canonical ip 1 (by decide) small true)
        .Normal_Alignment (by change (0 : Int) < 1; decide) (AlignmentOk.normal _ _)
    · apply translate v linear .Memory_Execute 1 rfl (by decide) (by decide) rfl rfl h.user small
      change allowed .Memory_Execute s.external ip 1
      apply allowed_iff.mpr
      intro i hi
      have : i = 0 := by omega
      simpa [this, addr] using mem.2

instance data : DataModel Process where
  DataReady := Controls
  Accessible k m a n := allowed k m a n = true
  dataReady_cs h := h.flat
  dataReady_lma h := h.efer.lma
  dataReady_debug h := h.debug
  dataReady_cpl h := by rw [h.user]; decide
  dataReady_smrr h := h.smrr
  dataReady_oracle h _ := h.transfer rfl
  modelReady_dataReady h := h
  dataReady_of_fixedPart h eq _ := h.transfer eq
  modelReady_segments h useStack := by
    change Controls _ at h
    rw [h.ss, h.ds]
    cases useStack <;> exact ⟨rfl, rfl⟩
  StoreSafe _ _ := True
  modelReady_memStore _ _ _ h _ _ eq _ := Controls.transfer h eq
  alignmentOff h := h.unaligned
  canonical h := h.canonical
  lass h := h.noLass
  accessible_present h i hi := (read_present _ _).mpr (permits_read (allowed_iff.mp h i hi))
  accessible_write _ _ h := h
  read_write_self m a n v h _ i hi := by
    have hr := permits_read (allowed_iff.mp h i hi)
    change read (write m (a + addr i) v) (a + addr i) = _
    simp [read, write, hr]
  read_write_offset m a x v h := read_write_other m a x v (fun eq => h (by rw [eq]))
  translate {s} h l k n hn pos size shadow supervisor cpl low access := by
    have user := cpl.trans h.user
    exact ⟨_, translate s l k n hn pos size shadow supervisor user low access,
      identityAccess l k n user⟩

instance stack : StackModel Process where
  modelReady_stack h := by
    change Controls _ at h
    rw [h.ss]
    rfl
  dataReady_cet h := (show Controls _ from h).cr4.toControlFlowEnforcementDisabled
  translateStack {s} h l n hn pos size shadow supervisor cpl low access := by
    change Controls s at h
    have user : l.translation_cpl = 3 := by rw [cpl, h.cs]; rfl
    exact ⟨_, translate s l .Memory_Write n hn pos size shadow supervisor user low access,
      identityAccess l .Memory_Write n user⟩

end SigabaNeo.Hardware.X86.Process
