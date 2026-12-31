import SigabaNeoStd.GPU.PTX.Block.Output
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttInverseBodySteps
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttPhases
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttViews

/-!
# The four output words of one thread of the inverse transform kernel

After the last barrier, thread `g` owns the coefficients `g`, `g + 256`,
`g + 512` and `g + 768` of its tile. For each of them the kernel reloads the
word from shared memory, multiplies it by the inverse of the size and by the
twiddle of its index, derives the address of the destination cell from the
view descriptor and stores four bytes there. The launch has `N = tile` and a
view of 32-bit words, so the branches at 416, 455, 521, 591 and 657 are taken.

| coefficient | instructions | store |
| --- | --- | --- |
| `g` | 410..455 | 457 |
| `g + 256` | 477..521 | 523 |
| `g + 512` | 551..591 | 593 |
| `g + 768` | 616..657 | 659 |
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Inverse.Output
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Transform

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-! ## Registers and address words -/

/-- The registers that survive the passes. All of them lie below 145. -/
abbrev held (b : Ports) (z j g p : ℕ) : SymRegs := kept g p (tailRegs false b z j g)

theorem held_lt (b : Ports) (z j g p : ℕ) (r : ℕ) (v : UInt64)
    (h : look (held b z j g p) r = some v) : r < 145 :=
  kept_lt (ρ := tailRegs false b z j g) rfl r v h

/-- Drop the registers written after the last barrier. -/
theorem settle {a : Thread} {pc : ℕ} {σ κ : SymRegs} (h : Abs a pc σ) (hf : Frame σ κ)
    (hκ : ∀ r v, look κ r = some v → r < 145) : Abs a pc κ :=
  h.sub fun r v k => hf r v (hκ r v k) k

variable {g : ℕ}

/-- Instructions 477..481: the shared address of coefficient `g + 256`. -/
theorem slot1 (hg : g < 256) :
    slotWord (slotWord (u 1024) (u g)) (u 256) = u (1024+4*(g+256)) := by
  rw [slotWord_eq (by omega),slotWord_eq (by omega)]
  exact congrArg u (by omega)

/-- Instructions 551..552. -/
theorem index2 (hg : g < 256) : low32 (low32 (u 256 + u g) + u 256) = u (g+512) := by
  rw [add_u (by omega),add_u (by omega)]
  exact congrArg u (by omega)

/-- Instructions 616..618. -/
theorem index3 (hg : g < 256) :
    low32 (low32 (low32 (u 256 + u g) + u 256) + u 256) = u (g+768) := by
  rw [add_u (by omega),add_u (by omega),add_u (by omega)]
  exact congrArg u (by omega)

/-! ## The stored word -/

variable {rows count packed p : ℕ} [Fact p.Prime] {heap : List Alloc} {b : Ports}
  {tab : Table p} {x y : ℕ → ZMod p} {M N : Mem} {i : ℕ}

/-- The two inlined products: by the inverse of the size, then by the twiddle. -/
theorem scaled (tab : Table p) (y : ℕ → ZMod p) (hi : i < 1024) :
    times (times (value y i) (u tab.scale) (u (shoupWord (shoup64 tab.scale p))) (u p))
        (u (tab.entry false i)) (u (shoupWord (shoup64 (tab.entry false i) p))) (u p) =
      value (lastValues tab false y) i := by
  change _ = u (Table.times (Table.times (y i) tab.scale) (tab.entry false i)).val
  rw [value,times_table tab (y i) tab.scale_lt,times_table tab _ (tab.entry_lt false hi)]

/-! ## The four coefficients -/

section
variable (t : Id rows count) (h : Input packed heap false t.1 b tab x)
  (m : Resident tab false t.1.val y M)
  (out : rowWords b.dst (poly t.1) N (lastValues tab false y))
  (same : ∀ l, fixedInputs b false l → (machine rows count packed heap false).init l = M l)
include h m out same

/-- Instructions 410..457: coefficient `g`. -/
theorem lane0 {a : Thread} (ha : Abs a 410 (held b (limb t.1) (poly t.1) t.2.val p)) :
    ∃ z, Lane (machine rows count packed heap false) t (outputReads b false t.1.val) M N a z
        (b.dst.field 4 (poly t.1*1024+t.2.val)) ∧
      Abs z 458 (held b (limb t.1) (poly t.1) t.2.val p) := by
  have hk : Loaded (machine rows count packed heap false) t :=
    ⟨rfl,(device rows count packed heap false).window t⟩
  have arr := (device rows count packed heap false).shared t
  have hg := t.2.isLt
  have hκ := held_lt b (limb t.1) (poly t.1) t.2.val p
  have v := h.dst t
  have r : Reached (machine rows count packed heap false) t (outputReads b false t.1.val) M N a
      410 (held b (limb t.1) (poly t.1) t.2.val p) := .start ha
  have r := r.reads (κ := held b (limb t.1) (poly t.1) t.2.val p) hk 5 [u 1024]
    [(358,u (1024+4*t.2.val)),(359,1)] rfl
    ⟨read_fixed same (size_load (fun _ _ => .inl trivial) false t),
      ⟨congrArg some (firstSlot hg),rfl,trivial⟩,by ntt_frame⟩ hκ
  have r := r.reads (κ := held b (limb t.1) (poly t.1) t.2.val p) hk 1 [value y t.2.val]
    [(360,value y t.2.val),(359,1)] rfl
    ⟨(m.data t.2.val (by omega)).load arr (by omega) (fun _ w => .inr ⟨t.2.val,by omega,w⟩),
      ⟨rfl,rfl,trivial⟩,by ntt_frame⟩ hκ
  have r := r.taken hk 1 rfl rfl (by decide)
  have r := r.reads (κ := held b (limb t.1) (poly t.1) t.2.val p) hk 25
    [u b.inv.addr,u tab.scale,u b.invShoup.addr,u (shoupWord (shoup64 tab.scale p)),
      u (tab.entry false t.2.val),u (shoupWord (shoup64 (tab.entry false t.2.val) p))]
    [(385,value (lastValues tab false y) t.2.val)] rfl
    ⟨read_fixed same (h.scaleRead t).1,read_fixed same (h.scale t).1,read_fixed same (h.scaleRead t).2,
      read_fixed same (h.scale t).2,read_fixed same (h.low t (by omega)),read_fixed same (h.high t (by omega)),
      ⟨congrArg some (scaled tab y (by omega)),trivial⟩,by ntt_frame⟩ hκ
  have r := r.reads (κ := held b (limb t.1) (poly t.1) t.2.val p) hk 12
    [u 4096,u b.dst.addr,u 4096,u 4,u 4]
    [(395,cellAddr b.dst (poly t.1) t.2.val),(397,1),
      (385,value (lastValues tab false y) t.2.val)] rfl
    ⟨read_fixed same v.rowStep,read_fixed same v.pointer,read_fixed same v.colStep,read_fixed same v.stride,
      read_fixed same v.width,⟨rfl,rfl,rfl,trivial⟩,by ntt_frame⟩ hκ
  have r := r.taken hk 1 rfl rfl (by decide)
  obtain ⟨z,l,hz⟩ := r
  obtain ⟨z',s,hz'⟩ := save (M := M) (cellAddr b.dst (poly t.1) t.2.val)
    (value (lastValues tab false y) t.2.val) hz hk rfl rfl rfl (h.storeCell t out (by omega))
  exact ⟨z',l.publish s,settle hz' (by ntt_frame) hκ⟩

/-- Instructions 458 and 477..523: coefficient `g + 256`. -/
theorem lane1 {a : Thread} (ha : Abs a 458 (held b (limb t.1) (poly t.1) t.2.val p)) :
    ∃ z, Lane (machine rows count packed heap false) t (outputReads b false t.1.val) M N a z
        (b.dst.field 4 (poly t.1*1024+(t.2.val+256))) ∧
      Abs z 524 (held b (limb t.1) (poly t.1) t.2.val p) := by
  have hk : Loaded (machine rows count packed heap false) t :=
    ⟨rfl,(device rows count packed heap false).window t⟩
  have arr := (device rows count packed heap false).shared t
  have hg := t.2.isLt
  have hκ := held_lt b (limb t.1) (poly t.1) t.2.val p
  have v := h.dst t
  have r : Reached (machine rows count packed heap false) t (outputReads b false t.1.val) M N a
      458 (held b (limb t.1) (poly t.1) t.2.val p) := .start ha
  have r := r.jump hk rfl
  have r := r.reads (κ := held b (limb t.1) (poly t.1) t.2.val p) hk 6 []
    [(415,u (1024+4*(t.2.val+256))),(416,u (t.2.val+256))] rfl
    ⟨⟨congrArg some (slot1 hg),congrArg some (StageRoots.next hg),trivial⟩,by ntt_frame⟩ hκ
  have r := r.reads (κ := held b (limb t.1) (poly t.1) t.2.val p) hk 26
    [u b.inv.addr,u tab.scale,u b.invShoup.addr,u (shoupWord (shoup64 tab.scale p)),
      value y (t.2.val+256),u (tab.entry false (t.2.val+256)),
      u (shoupWord (shoup64 (tab.entry false (t.2.val+256)) p))]
    [(442,value (lastValues tab false y) (t.2.val+256))] rfl
    ⟨read_fixed same (h.scaleRead t).1,read_fixed same (h.scale t).1,read_fixed same (h.scaleRead t).2,
      read_fixed same (h.scale t).2,
      (m.data (t.2.val+256) (by omega)).load arr (by omega)
        (fun _ w => .inr ⟨t.2.val+256,by omega,w⟩),
      read_fixed same (h.low t (by omega)),read_fixed same (h.high t (by omega)),
      ⟨congrArg some (scaled tab y (by omega)),trivial⟩,by ntt_frame⟩ hκ
  have r := r.reads (κ := held b (limb t.1) (poly t.1) t.2.val p) hk 12
    [u 4096,u b.dst.addr,u 4096,u 4,u 4]
    [(452,cellAddr b.dst (poly t.1) (t.2.val+256)),(454,1),
      (442,value (lastValues tab false y) (t.2.val+256))] rfl
    ⟨read_fixed same v.rowStep,read_fixed same v.pointer,read_fixed same v.colStep,read_fixed same v.stride,
      read_fixed same v.width,⟨rfl,rfl,rfl,trivial⟩,by ntt_frame⟩ hκ
  have r := r.taken hk 1 rfl rfl (by decide)
  obtain ⟨z,l,hz⟩ := r
  obtain ⟨z',s,hz'⟩ := save (M := M) (cellAddr b.dst (poly t.1) (t.2.val+256))
    (value (lastValues tab false y) (t.2.val+256)) hz hk rfl rfl rfl
    (h.storeCell t out (by omega))
  exact ⟨z',l.publish s,settle hz' (by ntt_frame) hκ⟩

/-- Instructions 524 and 551..593: coefficient `g + 512`. -/
theorem lane2 {a : Thread} (ha : Abs a 524 (held b (limb t.1) (poly t.1) t.2.val p)) :
    ∃ z, Lane (machine rows count packed heap false) t (outputReads b false t.1.val) M N a z
        (b.dst.field 4 (poly t.1*1024+(t.2.val+512))) ∧
      Abs z 594 (held b (limb t.1) (poly t.1) t.2.val p) := by
  have hk : Loaded (machine rows count packed heap false) t :=
    ⟨rfl,(device rows count packed heap false).window t⟩
  have arr := (device rows count packed heap false).shared t
  have hg := t.2.isLt
  have hκ := held_lt b (limb t.1) (poly t.1) t.2.val p
  have v := h.dst t
  have r : Reached (machine rows count packed heap false) t (outputReads b false t.1.val) M N a
      524 (held b (limb t.1) (poly t.1) t.2.val p) := .start ha
  have r := r.jump hk rfl
  have r := r.reads (κ := held b (limb t.1) (poly t.1) t.2.val p) hk 2 []
    [(476,u (t.2.val+512))] rfl
    ⟨⟨congrArg some (index2 hg),trivial⟩,by ntt_frame⟩ hκ
  have r := r.reads (κ := held b (limb t.1) (poly t.1) t.2.val p) hk 26
    [u b.inv.addr,u tab.scale,u b.invShoup.addr,u (shoupWord (shoup64 tab.scale p)),
      value y (t.2.val+512),u (tab.entry false (t.2.val+512)),
      u (shoupWord (shoup64 (tab.entry false (t.2.val+512)) p))]
    [(502,value (lastValues tab false y) (t.2.val+512))] rfl
    ⟨read_fixed same (h.scaleRead t).1,read_fixed same (h.scale t).1,read_fixed same (h.scaleRead t).2,
      read_fixed same (h.scale t).2,
      (m.data (t.2.val+512) (by omega)).load arr (by omega)
        (fun _ w => .inr ⟨t.2.val+512,by omega,w⟩),
      read_fixed same (h.low t (by omega)),read_fixed same (h.high t (by omega)),
      ⟨congrArg some (scaled tab y (by omega)),trivial⟩,by ntt_frame⟩ hκ
  have r := r.reads (κ := held b (limb t.1) (poly t.1) t.2.val p) hk 12
    [u 4096,u b.dst.addr,u 4096,u 4,u 4]
    [(512,cellAddr b.dst (poly t.1) (t.2.val+512)),(514,1),
      (502,value (lastValues tab false y) (t.2.val+512))] rfl
    ⟨read_fixed same v.rowStep,read_fixed same v.pointer,read_fixed same v.colStep,read_fixed same v.stride,
      read_fixed same v.width,⟨rfl,rfl,rfl,trivial⟩,by ntt_frame⟩ hκ
  have r := r.taken hk 1 rfl rfl (by decide)
  obtain ⟨z,l,hz⟩ := r
  obtain ⟨z',s,hz'⟩ := save (M := M) (cellAddr b.dst (poly t.1) (t.2.val+512))
    (value (lastValues tab false y) (t.2.val+512)) hz hk rfl rfl rfl
    (h.storeCell t out (by omega))
  exact ⟨z',l.publish s,settle hz' (by ntt_frame) hκ⟩

/-- Instructions 594 and 616..659: coefficient `g + 768`. -/
theorem lane3 {a : Thread} (ha : Abs a 594 (held b (limb t.1) (poly t.1) t.2.val p)) :
    ∃ z, Lane (machine rows count packed heap false) t (outputReads b false t.1.val) M N a z
        (b.dst.field 4 (poly t.1*1024+(t.2.val+768))) ∧
      Abs z 660 (held b (limb t.1) (poly t.1) t.2.val p) := by
  have hk : Loaded (machine rows count packed heap false) t :=
    ⟨rfl,(device rows count packed heap false).window t⟩
  have arr := (device rows count packed heap false).shared t
  have hg := t.2.isLt
  have hκ := held_lt b (limb t.1) (poly t.1) t.2.val p
  have v := h.dst t
  have r : Reached (machine rows count packed heap false) t (outputReads b false t.1.val) M N a
      594 (held b (limb t.1) (poly t.1) t.2.val p) := .start ha
  have r := r.jump hk rfl
  have r := r.reads (κ := held b (limb t.1) (poly t.1) t.2.val p) hk 3 []
    [(532,u (t.2.val+768))] rfl
    ⟨⟨congrArg some (index3 hg),trivial⟩,by ntt_frame⟩ hκ
  have r := r.reads (κ := held b (limb t.1) (poly t.1) t.2.val p) hk 26
    [value y (t.2.val+768),u b.inv.addr,u tab.scale,u b.invShoup.addr,
      u (shoupWord (shoup64 tab.scale p)),u (tab.entry false (t.2.val+768)),
      u (shoupWord (shoup64 (tab.entry false (t.2.val+768)) p))]
    [(558,value (lastValues tab false y) (t.2.val+768))] rfl
    ⟨(m.data (t.2.val+768) (by omega)).load arr (by omega)
        (fun _ w => .inr ⟨t.2.val+768,by omega,w⟩),
      read_fixed same (h.scaleRead t).1,read_fixed same (h.scale t).1,read_fixed same (h.scaleRead t).2,
      read_fixed same (h.scale t).2,read_fixed same (h.low t (by omega)),read_fixed same (h.high t (by omega)),
      ⟨congrArg some (scaled tab y (by omega)),trivial⟩,by ntt_frame⟩ hκ
  have r := r.reads (κ := held b (limb t.1) (poly t.1) t.2.val p) hk 12
    [u 4096,u b.dst.addr,u 4096,u 4,u 4]
    [(568,cellAddr b.dst (poly t.1) (t.2.val+768)),(570,1),
      (558,value (lastValues tab false y) (t.2.val+768))] rfl
    ⟨read_fixed same v.rowStep,read_fixed same v.pointer,read_fixed same v.colStep,read_fixed same v.stride,
      read_fixed same v.width,⟨rfl,rfl,rfl,trivial⟩,by ntt_frame⟩ hκ
  have r := r.taken hk 1 rfl rfl (by decide)
  obtain ⟨z,l,hz⟩ := r
  obtain ⟨z',s,hz'⟩ := save (M := M) (cellAddr b.dst (poly t.1) (t.2.val+768))
    (value (lastValues tab false y) (t.2.val+768)) hz hk rfl rfl rfl
    (h.storeCell t out (by omega))
  exact ⟨z',l.publish s,settle hz' (by ntt_frame) hκ⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Inverse.Output
