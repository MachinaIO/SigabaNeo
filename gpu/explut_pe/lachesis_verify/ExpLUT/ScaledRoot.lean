import ExpLUT.RootMath

namespace ExpLUT
open Lachesis Lachesis.Front Root
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def scaledRootBody : Code := kernel% "../ptx/probes.ptx" "scaled_root"

namespace Root

private abbrev At (e : E) (s : S) (pc : Nat) (tr : List Access) :=
  Cert e (fun _ => False) s (scaledRootBody.drop pc) tr

variable {e : E} {s : S} {tr : List Access}

-- Expose the operand values without reducing symbolic ALU expressions.
private theorem rr {o d tail x y a b}
    (ha : s.regs a = some x) (hb : s.regs b = some y) (har : 2 = o.arity)
    (hu : o.unspec [x,y] = none)
    (k : Cert e (fun _ => False) (s.set d (o.apply [x,y])).adv tail tr) :
    Cert e (fun _ => False) s ((none, .alu o d [.reg a, .reg b]) :: tail) tr :=
  Cert.alu [x,y] (by simp [TState.val, ha, hb]) har hu k

private theorem ri {o d tail x y a}
    (ha : s.regs a = some x) (har : 2 = o.arity) (hu : o.unspec [x,y] = none)
    (k : Cert e (fun _ => False) (s.set d (o.apply [x,y])).adv tail tr) :
    Cert e (fun _ => False) s ((none, .alu o d [.reg a, .imm y]) :: tail) tr :=
  Cert.alu [x,y] (by simp [TState.val, ha]) har hu k

private theorem reg {o d tail x a}
    (ha : s.regs a = some x) (har : 1 = o.arity) (hu : o.unspec [x] = none)
    (k : Cert e (fun _ => False) (s.set d (o.apply [x])).adv tail tr) :
    Cert e (fun _ => False) s ((none, .alu o d [.reg a]) :: tail) tr :=
  Cert.alu [x] (by simp [TState.val, ha]) har hu k

private theorem pick {d tail x y z a b c}
    (ha : s.regs a = some x) (hb : s.regs b = some y) (hc : s.regs c = some z)
    (k : Cert e (fun _ => False) (s.set d (sel x y z)).adv tail tr) :
    Cert e (fun _ => False) s ((none, .alu .selp d [.reg a, .reg b, .reg c]) :: tail) tr :=
  Cert.alu [x,y,z] (by simp [TState.val, ha, hb, hc]) rfl rfl k

private theorem jump {p n tail} (code : e.code = scaledRootBody) (hp : s.regs p = some 1)
    (k : At e {s with pc := n} n tr) :
    Cert e (fun _ => False) s ((some (p,true), .bra n) :: tail) tr :=
  Cert.take hp (by rw [code]; exact k)

private theorem go {n tail} (code : e.code = scaledRootBody)
    (k : At e {s with pc := n} n tr) :
    Cert e (fun _ => False) s ((none, .bra n) :: tail) tr :=
  Cert.goto (by rw [code]; exact k)

private def index (i : Nat) := (i + 4294967232) % 2^32

-- Each iteration tests bits i+1 and i. The low 32 bits of i-64 drive both shifts.
private def Frame (p a b i : Nat) (s : S) : Prop :=
  s.regs 0 = some p ∧ s.regs 1 = some a ∧ s.regs 2 = some b ∧
  s.regs 4 = some (index i) ∧ s.regs 5 = some (i+1) ∧ s.regs 6 = some i

private def live (even : Bool) (p a b i r : Nat) (s : S) : Prop :=
  Frame p a b i s ∧
  s.regs (if even then 60 else 8) = some (if even then i else i+1) ∧
  s.regs (if even then 58 else 3) = some (r/B) ∧
  s.regs (if even then 59 else 7) = some (r%B)

private def candidate (even : Bool) (p a b i r t : Nat) (s : S) : Prop :=
  live even p a b i r s ∧
  s.regs (if even then 64 else 13) = some (t/B) ∧
  s.regs (if even then 65 else 14) = some (t%B)

-- The two copies of the square-and-compare block begin at PCs 23 and 96.
private def pc (even : Bool) (n : Nat) := if even then n+73 else n
private def dst (even : Bool) (n : Nat) := if even then n+51 else n

variable {even : Bool} {p a b i r t : Nat}

private theorem squareBlock (hs : candidate even p a b i r t s) (ht : t < 2^96)
    (k : ∀ w : S, candidate even p a b i r t w →
      w.regs (dst even 32) = some (u₂ (t/B) (t%B)) →
      w.regs (dst even 29) = some (m₂ (t/B) (t%B)) →
      w.regs (dst even 45) = some 0 → At e w (pc even 56) tr) :
    At e s (pc even 23) tr := by
  have h := square ht
  have hx := hs.2.1
  have hy := hs.2.2
  have h3 : AluOp.apply (.setp .ne 16 true)
      [sel 1 0 (ov (u₁ (t/B) (t%B)) (u₂ (t/B) (t%B)) (c₂ (t/B) (t%B))),0] = 0 := by
    rw [h.third]
    rfl
  cases even <;> (
    refine rr hx hy rfl rfl ?_
    refine rr hx hx rfl rfl ?_
    refine Cert.alu _ rfl rfl rfl ?_
    refine rr hy hx rfl rfl ?_
    refine rr hy hy rfl rfl ?_
    iterate 4 refine Cert.alu _ rfl rfl rfl ?_
    refine rr hy hx rfl rfl ?_
    iterate 5 refine Cert.alu _ rfl rfl rfl ?_
    refine rr hx hx rfl rfl ?_
    iterate 2 refine Cert.alu _ rfl rfl rfl ?_
    refine Cert.skip (congrArg some h.first) ?_
    iterate 4 refine Cert.alu _ rfl rfl rfl ?_
    refine Cert.skip (congrArg some h.second) ?_
    iterate 8 refine Cert.alu _ rfl rfl rfl ?_
    refine Cert.skip (congrArg some h3) ?_
    exact k _ hs rfl rfl rfl)

private def test (n t : Nat) := if t^2 ≤ n then 1 else 0

private theorem comparison (code : e.code = scaledRootBody) (ha : a < B) (hb : b < B)
    (ht : t < 2^96) (hs : candidate even p a b i r t s)
    (hu : s.regs (dst even 32) = some (u₂ (t/B) (t%B)))
    (hv : s.regs (dst even 29) = some (m₂ (t/B) (t%B)))
    (hz : s.regs (dst even 45) = some 0)
    (k : ∀ w : S, candidate even p a b i r t w →
      w.regs (dst even 46) = some (test (mag a b*B) t) → At e w (pc even 80) tr) :
    At e s (pc even 56) tr := by
  have ra := hs.1.1.2.1
  have rb := hs.1.1.2.2.1
  have ry := hs.2.2
  let u := u₂ (t/B) (t%B)
  let v := m₂ (t/B) (t%B)
  let z := lo (t%B) (t%B)
  have h := square ht
  have htop : u < B := h.high
  have hmid : v < B := h.mid
  have hlow : z < B := h.low
  have value : t^2 = mag u v*B + z := h.value
  have less := Root.lt_eq htop ha
  have more := Root.gt_eq htop ha
  have ne := Root.neq_eq htop ha
  rcases lt_trichotomy u a with lt | eq | gt
  · rw [ite_eq_left lt] at less
    have out : 1 = test (mag a b*B) t := by
      unfold test mag B at *
      split <;> omega
    cases even <;> (
      refine rr hu ra rfl rfl ?_
      refine Cert.alu _ rfl rfl rfl ?_
      refine jump code (congrArg some less) ?_
      iterate 2 refine Cert.alu _ rfl rfl rfl ?_
      refine jump code rfl ?_
      exact k _ hs (congrArg some out))
  · rw [ite_eq_right (by omega : ¬ u < a)] at less
    rw [ite_eq_left eq] at ne
    rw [ite_eq_right (by omega : ¬ a < u)] at more
    have vl := Root.lt_eq hmid hb
    have vg := Root.gt_eq hmid hb
    rcases lt_trichotomy v b with low | equal | high
    · rw [ite_eq_left low] at vl
      have out : 1 = test (mag a b*B) t := by
        unfold test mag B at *
        split <;> omega
      have flag : AluOp.apply (.setp .ne 16 true) [sel 1 0 (lt v b),0] = 1 := by
        rw [vl]
        rfl
      cases even <;> (
        refine rr hu ra rfl rfl ?_
        refine Cert.alu _ rfl rfl rfl ?_
        refine Cert.skip (congrArg some less) ?_
        refine rr hu ra rfl rfl ?_
        refine Cert.alu _ rfl rfl rfl ?_
        refine Cert.skip (congrArg some ne) ?_
        refine rr hv rb rfl rfl ?_
        iterate 3 refine Cert.alu _ rfl rfl rfl ?_
        refine jump code (congrArg some flag) ?_
        exact k _ hs (congrArg some out))
    · rw [ite_eq_right (by omega : ¬ v < b)] at vl
      rw [ite_eq_right (by omega : ¬ b < v)] at vg
      have out : eq64 z 0 = test (mag a b*B) t := by
        rw [Root.eq64_eq hlow (by decide)]
        unfold test mag B at *
        split_ifs <;> omega
      have f : AluOp.apply (.setp .ne 16 true) [sel 1 0 (lt v b),0] = 0 := by rw [vl]; rfl
      have g : AluOp.apply (.setp .ne 16 true) [sel 1 0 (gt64 v b),0] = 0 := by rw [vg]; rfl
      cases even <;> (
        refine rr hu ra rfl rfl ?_
        refine Cert.alu _ rfl rfl rfl ?_
        refine Cert.skip (congrArg some less) ?_
        refine rr hu ra rfl rfl ?_
        refine Cert.alu _ rfl rfl rfl ?_
        refine Cert.skip (congrArg some ne) ?_
        refine rr hv rb rfl rfl ?_
        iterate 3 refine Cert.alu _ rfl rfl rfl ?_
        refine Cert.skip (congrArg some f) ?_
        refine rr hu ra rfl rfl ?_
        refine Cert.alu _ rfl rfl rfl ?_
        refine Cert.skip (congrArg some more) ?_
        refine rr hu ra rfl rfl ?_
        refine Cert.alu _ rfl rfl rfl ?_
        refine Cert.skip (congrArg some ne) ?_
        refine rr hv rb rfl rfl ?_
        iterate 2 refine Cert.alu _ rfl rfl rfl ?_
        refine reg hz rfl rfl ?_
        refine Cert.skip (congrArg some g) ?_
        refine rr ry ry rfl rfl ?_
        refine Cert.alu _ rfl rfl rfl ?_
        exact k _ hs (congrArg some out))
    · rw [ite_eq_right (by omega : ¬ v < b)] at vl
      rw [ite_eq_left high] at vg
      have out : 0 = test (mag a b*B) t := by
        unfold test mag B at *
        split <;> omega
      have f : AluOp.apply (.setp .ne 16 true) [sel 1 0 (lt v b),0] = 0 := by rw [vl]; rfl
      have g : AluOp.apply (.setp .ne 16 true) [sel 1 0 (gt64 v b),0] = 1 := by rw [vg]; rfl
      cases even <;> (
        refine rr hu ra rfl rfl ?_
        refine Cert.alu _ rfl rfl rfl ?_
        refine Cert.skip (congrArg some less) ?_
        refine rr hu ra rfl rfl ?_
        refine Cert.alu _ rfl rfl rfl ?_
        refine Cert.skip (congrArg some ne) ?_
        refine rr hv rb rfl rfl ?_
        iterate 3 refine Cert.alu _ rfl rfl rfl ?_
        refine Cert.skip (congrArg some f) ?_
        refine rr hu ra rfl rfl ?_
        refine Cert.alu _ rfl rfl rfl ?_
        refine Cert.skip (congrArg some more) ?_
        refine rr hu ra rfl rfl ?_
        refine Cert.alu _ rfl rfl rfl ?_
        refine Cert.skip (congrArg some ne) ?_
        refine rr hv rb rfl rfl ?_
        iterate 2 refine Cert.alu _ rfl rfl rfl ?_
        refine reg hz rfl rfl ?_
        refine jump code (congrArg some g) ?_
        exact k _ hs (congrArg some out))
  · rw [ite_eq_right (by omega : ¬ u < a)] at less
    rw [ite_eq_right (by omega : u ≠ a)] at ne
    rw [ite_eq_left gt] at more
    have out : 0 = test (mag a b*B) t := by
      unfold test mag B at *
      split <;> omega
    cases even <;> (
      refine rr hu ra rfl rfl ?_
      refine Cert.alu _ rfl rfl rfl ?_
      refine Cert.skip (congrArg some less) ?_
      refine rr hu ra rfl rfl ?_
      refine Cert.alu _ rfl rfl rfl ?_
      refine jump code (congrArg some ne) ?_
      iterate 2 refine Cert.alu _ rfl rfl rfl ?_
      refine Cert.skip rfl ?_
      refine rr hu ra rfl rfl ?_
      refine Cert.alu _ rfl rfl rfl ?_
      refine jump code (congrArg some more) ?_
      refine Cert.alu _ rfl rfl rfl ?_
      refine reg hz rfl rfl ?_
      refine jump code rfl ?_
      exact k _ hs (congrArg some out))

-- The first and second selp pairs write different registers.
private def selected (even : Bool) (p a b i r : Nat) (s : S) : Prop :=
  Frame p a b i s ∧
  s.regs (if even then 60 else 8) = some (if even then i else i+1) ∧
  s.regs (if even then 3 else 58) = some (r/B) ∧
  s.regs (if even then 7 else 59) = some (r%B)

private theorem trialBlock {j : Nat} (code : e.code = scaledRootBody)
    (ha : a < B) (hb : b < B) (h : Ready (mag a b*B) (j+1) r)
    (hs : candidate even p a b i r (r + 2^j) s)
    (k : ∀ w : S, selected even p a b i (choose (mag a b*B) j r) w →
      At e w (pc even 82) tr) : At e s (pc even 23) tr := by
  have ht : r + 2^j < 2^96 := by
    have h' := h.bound
    rw [pow_succ] at h'
    have := Nat.two_pow_pos j
    omega
  refine squareBlock hs ht ?_
  intro u hu hh hm hz
  refine comparison code ha hb ht hu hh hm hz ?_
  intro w hw flag
  have choose_hi : sel ((r + 2^j)/B) (r/B) (test (mag a b*B) (r + 2^j)) =
      choose (mag a b*B) j r / B := by
    unfold test choose
    split <;> rfl
  have choose_lo : sel ((r + 2^j)%B) (r%B) (test (mag a b*B) (r + 2^j)) =
      choose (mag a b*B) j r % B := by
    unfold test choose
    split <;> rfl
  cases even <;> (
    refine pick hw.2.1 hw.1.2.2.1 flag ?_
    refine pick hw.2.2 hw.1.2.2.2 flag ?_
    exact k _ ⟨hw.1.1, hw.1.2.1, congrArg some choose_hi, congrArg some choose_lo⟩)

private theorem oddBit (code : e.code = scaledRootBody) (hi : i ≤ 94)
    (h : Ready (mag a b*B) (i+2) r) (f : Frame p a b i s)
    (hx : s.regs 3 = some (r/B)) (hy : s.regs 7 = some (r%B))
    (k : ∀ w : S, candidate false p a b i r (r + 2^(i+1)) w → At e w 23 tr) :
    At e s 8 tr := by
  have ri4 := f.2.2.2.1
  have ri5 := f.2.2.2.2.1
  have idx : AluOp.apply (.add 32) [index i,65] = i+1 := by
    unfold index
    simp only [AluOp.apply]
    omega
  have flag : AluOp.apply (.setp .gt 32 false) [AluOp.apply (.add 32) [index i,65],63] =
      if 64 ≤ i+1 then 1 else 0 := by
    rw [idx]
    simp [AluOp.apply, Cmp.on, Cmp.test]
    split_ifs <;> omega
  refine ri ri4 rfl rfl ?_
  refine Cert.alu _ rfl rfl rfl ?_
  split at flag
  · rename_i hj
    obtain ⟨hhi,hlo⟩ := insertHigh h hj (by omega)
    have off : AluOp.apply (.add 32) [index i,1] = i+1-64 := by
      unfold index
      simp only [AluOp.apply]
      omega
    rw [← off] at hhi
    refine jump code (congrArg some flag) ?_
    refine ri ri4 rfl rfl ?_
    iterate 2 refine Cert.alu _ rfl rfl rfl ?_
    refine rr rfl hx rfl rfl ?_
    refine reg hy rfl rfl ?_
    refine go code ?_
    exact k _ ⟨⟨f, congrArg some idx, hx, hy⟩, congrArg some hhi, congrArg some hlo⟩
  · rename_i hj
    obtain ⟨hhi,hlo⟩ := insertLow h (by omega)
    have off : AluOp.apply (.cvt 32 64 false) [i+1] = i+1 := by
      simp [AluOp.apply]
      omega
    have val : insertBit (AluOp.apply (.cvt 32 64 false) [i+1]) (r%B) =
        (r + 2^(i+1))%B := by rw [off, hlo]
    refine Cert.skip (congrArg some flag) ?_
    refine go code ?_
    refine reg ri5 rfl rfl ?_
    iterate 2 refine Cert.alu _ rfl rfl rfl ?_
    refine rr rfl hy rfl rfl ?_
    refine reg hx rfl rfl ?_
    exact k _ ⟨⟨f, congrArg some idx, hx, hy⟩, congrArg some hhi, congrArg some val⟩

private theorem evenBit (code : e.code = scaledRootBody) (hi : i ≤ 94)
    (h : Ready (mag a b*B) (i+1) r) (hs : selected false p a b i r s)
    (k : ∀ w : S, candidate true p a b i r (r + 2^i) w → At e w 96 tr) :
    At e s 82 tr := by
  obtain ⟨f,ri8,hx,hy⟩ := hs
  have ri4 := f.2.2.2.1
  have ri6 := f.2.2.2.2.2
  have idx : AluOp.apply (.add 32) [i+1,4294967295] = i := by
    simp only [AluOp.apply]
    omega
  have flag : AluOp.apply (.setp .gt 32 false)
      [AluOp.apply (.add 32) [i+1,4294967295],63] = if 64 ≤ i then 1 else 0 := by
    rw [idx]
    simp [AluOp.apply, Cmp.on, Cmp.test]
    split_ifs <;> omega
  refine ri ri8 rfl rfl ?_
  refine Cert.alu _ rfl rfl rfl ?_
  split at flag
  · rename_i hj
    obtain ⟨hhi,hlo⟩ := insertHigh h hj (by omega)
    have off : index i = i-64 := by unfold index; omega
    rw [← off] at hhi
    refine jump code (congrArg some flag) ?_
    refine Cert.alu _ rfl rfl rfl ?_
    refine rr rfl ri4 rfl rfl ?_
    refine rr rfl hx rfl rfl ?_
    refine reg hy rfl rfl ?_
    refine go code ?_
    exact k _ ⟨⟨f, congrArg some idx, hx, hy⟩, congrArg some hhi, congrArg some hlo⟩
  · rename_i hj
    obtain ⟨hhi,hlo⟩ := insertLow h (by omega)
    have off : AluOp.apply (.cvt 32 64 false) [i] = i := by
      simp [AluOp.apply]
      omega
    have val : insertBit (AluOp.apply (.cvt 32 64 false) [i]) (r%B) =
        (r + 2^i)%B := by rw [off, hlo]
    refine Cert.skip (congrArg some flag) ?_
    refine go code ?_
    refine reg ri6 rfl rfl ?_
    iterate 2 refine Cert.alu _ rfl rfl rfl ?_
    refine rr rfl hy rfl rfl ?_
    refine reg hx rfl rfl ?_
    exact k _ ⟨⟨f, congrArg some idx, hx, hy⟩, congrArg some hhi, congrArg some val⟩

private theorem iteration (code : e.code = scaledRootBody) (ha : a < B) (hb : b < B)
    (hi : i ≤ 94) (h : Ready (mag a b*B) (i+2) r) (f : Frame p a b i s)
    (hx : s.regs 3 = some (r/B)) (hy : s.regs 7 = some (r%B))
    (k : ∀ (w : S) (v : Nat), Ready (mag a b*B) i v →
      selected true p a b i v w → At e w 155 tr) :
    At e s 8 tr := by
  refine oddBit code hi h f hx hy ?_
  intro w hw
  refine trialBlock code ha hb h hw ?_
  intro u hu
  refine evenBit code hi (advance h) hu ?_
  intro v hv
  refine trialBlock code ha hb (advance h) hv ?_
  exact fun z hz => k z _ (advance (advance h)) hz

private theorem backEdge (code : e.code = scaledRootBody) (hi : i ≤ 94) (hp : 2 ≤ i)
    (hs : selected true p a b i r s)
    (k : ∀ w : S, Frame p a b (i-2) w → w.regs 3 = some (r/B) →
      w.regs 7 = some (r%B) → At e w 8 tr) :
    At e s 155 tr := by
  obtain ⟨⟨r0,r1,r2,r4,r5,r6⟩,r60,hx,hy⟩ := hs
  have idx : AluOp.apply (.add 32) [index i,4294967294] = index (i-2) := by
    unfold index
    simp only [AluOp.apply]
    omega
  have odd : add (i+1) 18446744073709551614 = i-2+1 := by
    simp only [add, AluOp.apply]
    omega
  have even : add i 18446744073709551614 = i-2 := by
    simp only [add, AluOp.apply]
    omega
  have flag : AluOp.apply (.setp .ne 32 true) [i,0] = 1 := by
    simp [AluOp.apply, Cmp.on, Cmp.test, toInt]
    split_ifs <;> omega
  refine ri r4 rfl rfl ?_
  refine ri r5 rfl rfl ?_
  refine ri r6 rfl rfl ?_
  refine ri r60 rfl rfl ?_
  refine jump code (congrArg some flag) ?_
  exact k _ ⟨r0,r1,r2,congrArg some idx,congrArg some odd,congrArg some even⟩ hx hy

private theorem stores (h : Ready (mag a b*B) 0 r) (hs : selected true p a b 0 r s) :
    At e s 155 (pairOut p (Nat.sqrt (mag a b*B))) := by
  have hr : r = Nat.sqrt (mag a b*B) := Nat.eq_sqrt'.mpr ⟨h.lower, h.upper⟩
  rw [← hr]
  obtain ⟨⟨r0,_,_,r4,r5,r6⟩,r60,hx,hy⟩ := hs
  refine ri r4 rfl rfl ?_
  refine ri r5 rfl rfl ?_
  refine ri r6 rfl rfl ?_
  refine ri r60 rfl rfl ?_
  refine Cert.skip rfl ?_
  refine reg r0 rfl rfl ?_
  refine Cert.store (r/B) rfl hx ?_
  unfold second
  rw [← Nat.mod_mod r B]
  refine Cert.store (r%B) rfl hy ?_
  exact Cert.stop rfl

private theorem loop (code : e.code = scaledRootBody) (ha : a < B) (hb : b < B)
    (j : Nat) (hi : 2*j ≤ 94) (h : Ready (mag a b*B) (2*j+2) r)
    (f : Frame p a b (2*j) s) (hx : s.regs 3 = some (r/B)) (hy : s.regs 7 = some (r%B)) :
    At e s 8 (pairOut p (Nat.sqrt (mag a b*B))) := by
  induction j generalizing r s with
  | zero =>
    refine iteration code ha hb hi h f hx hy ?_
    exact fun _ _ hv hw => stores hv hw
  | succ j ih =>
    refine iteration code ha hb hi h f hx hy ?_
    intro w v hv hw
    refine backEdge code hi (by omega) hw ?_
    intro z f' hx' hy'
    rw [show 2*(j+1)-2 = 2*j by omega] at f'
    rw [show 2*(j+1) = 2*j+2 by omega] at hv
    exact ih (by omega) hv f' hx' hy'

end Root

/-- The 48 two-bit iterations in the decoded PTX store the high and low words
of the floor square root of the unsigned Q64.64 input scaled by 2^64. -/
theorem scaled_root (p a b : Nat) (ha : a < B) (hb : b < B) :
    Refines scaledRootBody (params [p,a,b] ++ pairOut p (Nat.sqrt (mag a b*B))) := by
  intro e code entry ok
  refine prefixCert ?_ code entry ok
  have h : Ready (mag a b*B) (2*47+2) 0 := by
    refine ⟨dvd_zero _, by decide, by simp, ?_⟩
    unfold mag B at *
    omega
  iterate 3 refine Cert.load rfl ?_
  iterate 5 refine Cert.alu _ rfl rfl rfl ?_
  exact Root.loop code ha hb 47 (by decide) h ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl

#print axioms scaled_root
end ExpLUT
