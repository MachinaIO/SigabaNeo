import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetBroadcastGroup
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetShuffle

/-!
# The eight index shuffles of gadget_kernel

A round of `GadgetStream::sample` broadcasts four words of the winning lane:
the high and low halves of the candidate, its test and the acceptance flag.
The decoded body holds the round twice.

| word       | first copy | source | destination | second copy | source | destination |
|------------|-----------:|-------:|------------:|------------:|-------:|------------:|
| high half  |        407 |    354 |         356 |        2865 |   2562 |        2564 |
| low half   |        408 |    353 |         358 |        2866 |   2561 |        2566 |
| test       |        412 |    208 |         363 |        2870 |   2414 |        2571 |
| acceptance |       2485 |   2240 |        2241 |        4949 |   4450 |        4451 |

The predicate register follows the destination. The first copy reads the
index of the winner from register 350 and the control 6175 from register 355.
The second copy reads them from registers 2558 and 2563. Both read the mask
of the group from register 190.

The eight threads of coefficient `k` are one octet. Thread `t` is slot
`Entry.lane t` of octet `k%4` of its physical warp, so the mask is
`255 << 8*(k%4)`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Shuffle
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Entry (machine Id)
open Broadcast (group)

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-! ## The instructions -/

/-- The high half of the candidate in the first copy. -/
def high₁ : Site := ⟨407,354,350,355,190,356,357⟩

/-- The low half of the candidate in the first copy. -/
def low₁ : Site := ⟨408,353,350,355,190,358,359⟩

/-- The test of the candidate in the first copy. -/
def test₁ : Site := ⟨412,208,350,355,190,363,364⟩

/-- The acceptance flag in the first copy. -/
def accept₁ : Site := ⟨2485,2240,350,355,190,2241,2242⟩

/-- The high half of the candidate in the second copy. -/
def high₂ : Site := ⟨2865,2562,2558,2563,190,2564,2565⟩

/-- The low half of the candidate in the second copy. -/
def low₂ : Site := ⟨2866,2561,2558,2563,190,2566,2567⟩

/-- The test of the candidate in the second copy. -/
def test₂ : Site := ⟨2870,2414,2558,2563,190,2571,2572⟩

/-- The acceptance flag in the second copy. -/
def accept₂ : Site := ⟨4949,4450,2558,2563,190,4451,4452⟩

theorem high₁_code : high₁.Code gadget_kernel.body := rfl

theorem low₁_code : low₁.Code gadget_kernel.body := rfl

theorem test₁_code : test₁.Code gadget_kernel.body := rfl

theorem accept₁_code : accept₁.Code gadget_kernel.body := rfl

theorem high₂_code : high₂.Code gadget_kernel.body := rfl

theorem low₂_code : low₂.Code gadget_kernel.body := rfl

theorem test₂_code : test₂.Code gadget_kernel.body := rfl

theorem accept₂_code : accept₂.Code gadget_kernel.body := rfl

/-- The sites of the kernel. Each writes two fresh registers. -/
def Listed (v : Site) : Prop :=
  v = high₁ ∨ v = low₁ ∨ v = test₁ ∨ v = accept₁ ∨
    v = high₂ ∨ v = low₂ ∨ v = test₂ ∨ v = accept₂

theorem Listed.code {v : Site} (h : Listed v) : v.Code gadget_kernel.body := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [high₁_code,low₁_code,test₁_code,accept₁_code,
    high₂_code,low₂_code,test₂_code,accept₂_code]

/-- The destination and the predicate are distinct, and neither is an operand. -/
theorem Listed.fresh {v : Site} (h : Listed v) :
    v.dst ≠ v.flag ∧ ∀ r ∈ [v.src,v.idx,v.ctl,v.mask], r ≠ v.dst ∧ r ≠ v.flag := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-! ## The octet of a coefficient -/

variable {p : Entry.Params} {k w l : ℕ} {f : ℕ → ℕ} {s : Thread} {v : Site}
  {x : State (Id p)} {R W : Loc → Prop} {M N : Mem} {H : Id p → Thread → Prop}

/-- Thread `t` of coefficient `k` is slot `Entry.lane t` of octet `k%4`. -/
theorem placed (k : ℕ) : Placed (machine p) (group (p := p) k) (k%4) Entry.lane := by
  intro t ht
  have hc : Entry.coeff t = k := ht
  exact ⟨Entry.lane_lt t,hc ▸ Broadcast.lane_val t⟩

/-- The mask of the group at position `g = k%4*8`, as register 190 holds it. -/
theorem member_group (k : ℕ) : member (k%4) = 255*2^(k%4*8) := by
  rw [member,Nat.mul_comm (k%4) 8]

private theorem octet_lt (k : ℕ) : k%4 < 4 := Nat.mod_lt _ (by decide)

/-! ## Any shuffle of the kernel -/

/-- The exchange of one lane, from its raw registers. -/
theorem lane (code : v.Code gadget_kernel.body) (hw : w < 8) (t : Id p)
    (h : v.Ready f w (Entry.coeff t%4) (Entry.lane t) s) :
    Exchange .octet ((machine p).env t) s (offers v.pc (Entry.coeff t%4) f) (v.cast f w s) :=
  h.exchange code (octet_lt _) (Entry.lane_lt t) hw (Broadcast.lane_val t)

/-- The eight lanes of a coefficient take the shuffle in one step. Slot `l`
sends `f l` and every lane receives the word of slot `w`. -/
theorem octet (code : v.Code gadget_kernel.body) (hk : k < 8*p.blocks) (hw : w < 8)
    (ready : ∀ t, Entry.coeff t = k → v.Ready f w (k%4) (Entry.lane t) (x.thread t)) :
    Block.Spec (machine p) (group k) 1 blank blank x (after v f w x) :=
  spec (Broadcast.cover hk) (fun _ _ => code) (octet_lt k) hw (placed k) ready

/-- Continue the lanes of a coefficient that stop at the shuffle in finitely
many local states. -/
theorem follow (code : v.Code gadget_kernel.body) (hk : k < 8*p.blocks) (hw : w < 8)
    (pre : Choice.Run (machine p) (group k) 1 R W x M H)
    (finite : ∀ t, Entry.coeff t = k → Set.Finite {s | H t s})
    (ready : ∀ t s, Entry.coeff t = k → H t s → v.Ready f w (k%4) (Entry.lane t) s)
    (start : ∀ l, R l → ¬W l → x.mem l = M l) :
    Choice.Run (machine p) (group k) 1 R W x M (Moved v f w H) :=
  moved pre finite (Broadcast.cover hk) (fun _ _ => code) (octet_lt k) hw (placed k) ready start

/-- Join the divergent paths of the eight lanes of a coefficient and issue
their common shuffle. Retain a finite set of local states for the
continuation. -/
theorem gather (code : v.Code gadget_kernel.body) (hk : k < 8*p.blocks) (hw : w < 8)
    (rd wr : Id p → Loc → Prop)
    (inputs : ∀ t, Entry.coeff t = k → ∀ l, rd t l → R l)
    (outputs : ∀ l, W l ↔ ∃ t, Entry.coeff t = k ∧ wr t l)
    (free : ∀ t u, Entry.coeff t = k → Entry.coeff u = k →
      ∀ l, wr t l → rd u l ∨ wr u l → t = u)
    (go : ∀ t, Entry.coeff t = k →
      Choice.FiniteLane (machine p) t (rd t) x.mem N (x.thread t) (H t) (wr t))
    (ready : ∀ t s, Entry.coeff t = k → H t s → v.Ready f w (k%4) (Entry.lane t) s)
    (start : ∀ l, R l → ¬W l → x.mem l = N l) :
    ∃ F : Id p → Thread → Prop, (∀ t, Entry.coeff t = k → Set.Finite {s | F t s}) ∧
      (∀ t s, Entry.coeff t = k → F t s → Moved v f w H t s) ∧
      Choice.Run (machine p) (group k) 1 R W x N F :=
  collect (Broadcast.cover hk) (fun _ _ => code) (octet_lt k) hw (placed k) rd wr
    inputs outputs free go ready start

/-- A lane of coefficient `k` is ready once its bank holds the operands with
the mask `255 << k%4*8`. -/
theorem ready_abs {ρ : SymRegs} {a : UInt64} (hw : w < 8) (h : Abs s v.pc ρ)
    (src : look ρ v.src = some a) (idx : look ρ v.idx = some (UInt64.ofNat w))
    (ctl : look ρ v.ctl = some 6175)
    (mask : look ρ v.mask = some (UInt64.ofNat (255*2^(k%4*8)))) (ha : a.toNat = f l) :
    v.Ready f w (k%4) l s :=
  Site.Ready.ofAbs h ⟨src,idx,ctl,member_group k ▸ mask,trivial⟩ ha hw (octet_lt k)

/-- Everything a listed shuffle leaves in a lane. -/
theorem Listed.cast {q : ℕ} (hv : Listed v) (h : v.Ready f w q l s) :
    (v.cast f w s).fault = false ∧ (v.cast f w s).pc = v.pc+1 ∧
      (v.cast f w s).regs v.dst = some (f w % 2^32) ∧
      (v.cast f w s).regs v.flag = some 1 ∧
      ∀ r, r ≠ v.dst → r ≠ v.flag → (v.cast f w s).regs r = s.regs r :=
  h.cast hv.fresh.1

/-! ## The four words of the first copy -/

theorem high₁_ready (safe : s.fault = false) (line : s.pc = 407)
    (src : s.regs 354 = some (f l)) (idx : s.regs 350 = some w)
    (ctl : s.regs 355 = some 6175) (mask : s.regs 190 = some (255*2^(k%4*8))) :
    high₁.Ready f w (k%4) l s :=
  ⟨safe,line,src,idx,ctl,member_group k ▸ mask⟩

/-- Register 356 holds the high half of the winner and register 357 is true. -/
theorem high₁_cast {q : ℕ} (h : high₁.Ready f w q l s) :
    (high₁.cast f w s).fault = false ∧ (high₁.cast f w s).pc = 408 ∧
      (high₁.cast f w s).regs 356 = some (f w % 2^32) ∧
      (high₁.cast f w s).regs 357 = some 1 ∧
      ∀ r, r ≠ 356 → r ≠ 357 → (high₁.cast f w s).regs r = s.regs r :=
  h.cast (by decide)

theorem low₁_ready (safe : s.fault = false) (line : s.pc = 408)
    (src : s.regs 353 = some (f l)) (idx : s.regs 350 = some w)
    (ctl : s.regs 355 = some 6175) (mask : s.regs 190 = some (255*2^(k%4*8))) :
    low₁.Ready f w (k%4) l s :=
  ⟨safe,line,src,idx,ctl,member_group k ▸ mask⟩

/-- Register 358 holds the low half of the winner and register 359 is true. -/
theorem low₁_cast {q : ℕ} (h : low₁.Ready f w q l s) :
    (low₁.cast f w s).fault = false ∧ (low₁.cast f w s).pc = 409 ∧
      (low₁.cast f w s).regs 358 = some (f w % 2^32) ∧
      (low₁.cast f w s).regs 359 = some 1 ∧
      ∀ r, r ≠ 358 → r ≠ 359 → (low₁.cast f w s).regs r = s.regs r :=
  h.cast (by decide)

theorem test₁_ready (safe : s.fault = false) (line : s.pc = 412)
    (src : s.regs 208 = some (f l)) (idx : s.regs 350 = some w)
    (ctl : s.regs 355 = some 6175) (mask : s.regs 190 = some (255*2^(k%4*8))) :
    test₁.Ready f w (k%4) l s :=
  ⟨safe,line,src,idx,ctl,member_group k ▸ mask⟩

/-- Register 363 holds the test of the winner and register 364 is true. -/
theorem test₁_cast {q : ℕ} (h : test₁.Ready f w q l s) :
    (test₁.cast f w s).fault = false ∧ (test₁.cast f w s).pc = 413 ∧
      (test₁.cast f w s).regs 363 = some (f w % 2^32) ∧
      (test₁.cast f w s).regs 364 = some 1 ∧
      ∀ r, r ≠ 363 → r ≠ 364 → (test₁.cast f w s).regs r = s.regs r :=
  h.cast (by decide)

theorem accept₁_ready (safe : s.fault = false) (line : s.pc = 2485)
    (src : s.regs 2240 = some (f l)) (idx : s.regs 350 = some w)
    (ctl : s.regs 355 = some 6175) (mask : s.regs 190 = some (255*2^(k%4*8))) :
    accept₁.Ready f w (k%4) l s :=
  ⟨safe,line,src,idx,ctl,member_group k ▸ mask⟩

/-- Register 2241 holds the acceptance flag of the winner and register 2242 is true. -/
theorem accept₁_cast {q : ℕ} (h : accept₁.Ready f w q l s) :
    (accept₁.cast f w s).fault = false ∧ (accept₁.cast f w s).pc = 2486 ∧
      (accept₁.cast f w s).regs 2241 = some (f w % 2^32) ∧
      (accept₁.cast f w s).regs 2242 = some 1 ∧
      ∀ r, r ≠ 2241 → r ≠ 2242 → (accept₁.cast f w s).regs r = s.regs r :=
  h.cast (by decide)

/-! ## The four words of the second copy -/

theorem high₂_ready (safe : s.fault = false) (line : s.pc = 2865)
    (src : s.regs 2562 = some (f l)) (idx : s.regs 2558 = some w)
    (ctl : s.regs 2563 = some 6175) (mask : s.regs 190 = some (255*2^(k%4*8))) :
    high₂.Ready f w (k%4) l s :=
  ⟨safe,line,src,idx,ctl,member_group k ▸ mask⟩

/-- Register 2564 holds the high half of the winner and register 2565 is true. -/
theorem high₂_cast {q : ℕ} (h : high₂.Ready f w q l s) :
    (high₂.cast f w s).fault = false ∧ (high₂.cast f w s).pc = 2866 ∧
      (high₂.cast f w s).regs 2564 = some (f w % 2^32) ∧
      (high₂.cast f w s).regs 2565 = some 1 ∧
      ∀ r, r ≠ 2564 → r ≠ 2565 → (high₂.cast f w s).regs r = s.regs r :=
  h.cast (by decide)

theorem low₂_ready (safe : s.fault = false) (line : s.pc = 2866)
    (src : s.regs 2561 = some (f l)) (idx : s.regs 2558 = some w)
    (ctl : s.regs 2563 = some 6175) (mask : s.regs 190 = some (255*2^(k%4*8))) :
    low₂.Ready f w (k%4) l s :=
  ⟨safe,line,src,idx,ctl,member_group k ▸ mask⟩

/-- Register 2566 holds the low half of the winner and register 2567 is true. -/
theorem low₂_cast {q : ℕ} (h : low₂.Ready f w q l s) :
    (low₂.cast f w s).fault = false ∧ (low₂.cast f w s).pc = 2867 ∧
      (low₂.cast f w s).regs 2566 = some (f w % 2^32) ∧
      (low₂.cast f w s).regs 2567 = some 1 ∧
      ∀ r, r ≠ 2566 → r ≠ 2567 → (low₂.cast f w s).regs r = s.regs r :=
  h.cast (by decide)

theorem test₂_ready (safe : s.fault = false) (line : s.pc = 2870)
    (src : s.regs 2414 = some (f l)) (idx : s.regs 2558 = some w)
    (ctl : s.regs 2563 = some 6175) (mask : s.regs 190 = some (255*2^(k%4*8))) :
    test₂.Ready f w (k%4) l s :=
  ⟨safe,line,src,idx,ctl,member_group k ▸ mask⟩

/-- Register 2571 holds the test of the winner and register 2572 is true. -/
theorem test₂_cast {q : ℕ} (h : test₂.Ready f w q l s) :
    (test₂.cast f w s).fault = false ∧ (test₂.cast f w s).pc = 2871 ∧
      (test₂.cast f w s).regs 2571 = some (f w % 2^32) ∧
      (test₂.cast f w s).regs 2572 = some 1 ∧
      ∀ r, r ≠ 2571 → r ≠ 2572 → (test₂.cast f w s).regs r = s.regs r :=
  h.cast (by decide)

theorem accept₂_ready (safe : s.fault = false) (line : s.pc = 4949)
    (src : s.regs 4450 = some (f l)) (idx : s.regs 2558 = some w)
    (ctl : s.regs 2563 = some 6175) (mask : s.regs 190 = some (255*2^(k%4*8))) :
    accept₂.Ready f w (k%4) l s :=
  ⟨safe,line,src,idx,ctl,member_group k ▸ mask⟩

/-- Register 4451 holds the acceptance flag of the winner and register 4452 is true. -/
theorem accept₂_cast {q : ℕ} (h : accept₂.Ready f w q l s) :
    (accept₂.cast f w s).fault = false ∧ (accept₂.cast f w s).pc = 4950 ∧
      (accept₂.cast f w s).regs 4451 = some (f w % 2^32) ∧
      (accept₂.cast f w s).regs 4452 = some 1 ∧
      ∀ r, r ≠ 4451 → r ≠ 4452 → (accept₂.cast f w s).regs r = s.regs r :=
  h.cast (by decide)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Shuffle
