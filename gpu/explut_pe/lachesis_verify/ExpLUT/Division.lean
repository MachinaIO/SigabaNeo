import ExpLUT.DivBit
import ExpLUT.DivPack

namespace ExpLUT
open Lachesis Lachesis.Front

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def signedDivBody : Code := kernel% "../ptx/signed.ptx" "signed_div"

namespace Division

private abbrev At (e : E) (cut : S → Prop) (s : S) (pc : Nat) (tr : List Access) :=
  Cert e cut s (signedDivBody.drop pc) tr

variable {e : E} {cut : S → Prop} {s : S} {tr : List Access}

private theorem save {r x : Nat} (h : s.regs r = some x) : s = s.set r x := by
  have he : s.regs = fun i => if i = r then some x else s.regs i := by
    funext i
    split
    · subst i; exact h
    rfl
  unfold TState.set
  exact congrArg (fun f => {s with regs := f}) he

private theorem jump {p n tail} (code : e.code = signedDivBody) (hp : s.regs p = some 1)
    (k : At e cut {s with pc := n} n tr) :
    Cert e cut s ((some (p,true), .bra n) :: tail) tr :=
  Cert.take hp (by rw [code]; exact k)

private theorem top {x : Nat} (hx : x < B) :
    AluOp.apply (.setp .lt 64 true) [x,0] = if B/2 ≤ x then 1 else 0 := by
  unfold B at *
  simp [AluOp.apply,Cmp.on,Cmp.test,toInt]
  split_ifs <;> omega

private theorem compare {x y : Nat} (hx : x < B) (hy : y < B) :
    lt x y = (if x < y then 1 else 0) ∧
    AluOp.apply (.setp .ne 64 true) [x,y] = if x ≠ y then 1 else 0 := by
  unfold B at *
  simp [lt,AluOp.apply,Cmp.on,Cmp.test,toInt]
  split_ifs <;> omega

/-- Four copies of the restoring comparison and conditional two-word subtraction. -/
private inductive Pass | first | second | third | fourth
private def Pass.pick (j : Pass) {α : Type} (a b c d : α) : α :=
  match j with
  | .first => a
  | .second => b
  | .third => c
  | .fourth => d

private def Pass.keep (j : Pass) := [0,1,2,3,4,5,6,14,15,17,18] ++
  j.pick [19] [32,41] [67] [92]

private theorem restore (j : Pass) (code : e.code = signedDivBody)
    {c d h u v : Nat} (hc : c < B) (hd : d < B) (hh : h < B) (hu : u < B) (hv : v < B)
    (rc : s.regs 3 = some c) (rd : s.regs 4 = some d)
    (rh : s.regs (j.pick 16 26 48 75) = some h)
    (ru : s.regs (j.pick 26 48 75 16) = some u)
    (rv : s.regs (j.pick 30 53 80 11) = some v)
    (k : ∀ t : S, (∀ r ∈ j.keep, t.regs r = s.regs r) →
      t.regs (j.pick 26 48 75 16) = some (if divTake h u v c d then subH u v c d else u) →
      t.regs (j.pick 30 53 80 11) = some (if divTake h u v c d then sub v d else v) →
      t.regs (j.pick 32 55 82 103) = some (divTake h u v c d).toNat →
      At e cut t (j.pick 50 82 118 150) tr) :
    At e cut s (j.pick 31 63 99 131) tr := by
  have ht := top hh
  obtain ⟨hl,hn⟩ := compare hu hc
  have hvd := (compare hv hd).1
  rw [save rc,save rd,save rh,save ru,save rv]
  by_cases hit : B/2 ≤ h
  · have take : divTake h u v c d = true := by simp [divTake,hit]
    rw [take] at k
    rw [ite_eq_left hit] at ht
    cases j <;> (
      iterate 2 refine Cert.alu _ rfl rfl rfl ?_
      refine jump code (congrArg some ht) ?_
      refine Cert.alu _ rfl rfl rfl (Cert.skip rfl ?_)
      iterate 5 refine Cert.alu _ rfl rfl rfl ?_
      refine k _ ?_ rfl rfl rfl
      intro r hr
      simp [Pass.keep,Pass.pick] at hr
      rcases hr with h|h|h|h|h|h|h|h|h|h|h|h <;> first | (subst r; first | rfl | exact rc.symm | exact rd.symm) | rcases h with rfl|rfl <;> rfl)
  rw [ite_eq_right hit] at ht
  rcases lt_trichotomy u c with low|eq|high
  · have take : divTake h u v c d = false := by
      unfold divTake; apply decide_eq_false; unfold mag; unfold B at *; omega
    rw [take] at k
    rw [ite_eq_left low] at hl
    cases j <;> (
      iterate 2 refine Cert.alu _ rfl rfl rfl ?_
      refine Cert.skip (congrArg some ht) ?_
      iterate 2 refine Cert.alu _ rfl rfl rfl ?_
      refine jump code (congrArg some hl) ?_
      iterate 2 refine Cert.alu _ rfl rfl rfl ?_
      refine jump code rfl ?_
      refine k _ ?_ rfl rfl rfl
      intro r hr
      simp [Pass.keep,Pass.pick] at hr
      rcases hr with h|h|h|h|h|h|h|h|h|h|h|h <;> first | (subst r; first | rfl | exact rc.symm | exact rd.symm) | rcases h with rfl|rfl <;> rfl)
  · rw [ite_eq_right (by omega : ¬u < c)] at hl
    rw [ite_eq_right (by omega : ¬u ≠ c)] at hn
    by_cases low : v < d
    · have take : divTake h u v c d = false := by simp [divTake,hit,eq,mag,low]
      have flag : AluOp.apply (.setp .eq 16 true) [sel 1 0 (lt v d),0] = 0 := by
        rw [hvd,ite_eq_left low]; rfl
      rw [take] at k
      cases j <;> (
        iterate 2 refine Cert.alu _ rfl rfl rfl ?_
        refine Cert.skip (congrArg some ht) ?_
        iterate 2 refine Cert.alu _ rfl rfl rfl ?_
        refine Cert.skip (congrArg some hl) ?_
        iterate 2 refine Cert.alu _ rfl rfl rfl ?_
        refine Cert.skip (congrArg some hn) ?_
        iterate 4 refine Cert.alu _ rfl rfl rfl ?_
        refine jump code (congrArg some (congrArg (fun z => AluOp.apply (.not 1) [z]) flag)) ?_
        refine k _ ?_ rfl rfl (congrArg some flag)
        intro r hr
        simp [Pass.keep,Pass.pick] at hr
        rcases hr with h|h|h|h|h|h|h|h|h|h|h|h <;> first | (subst r; first | rfl | exact rc.symm | exact rd.symm) | rcases h with rfl|rfl <;> rfl)
    · have take : divTake h u v c d = true := by simp [divTake,hit,eq,mag,le_of_not_gt low]
      have flag : AluOp.apply (.setp .eq 16 true) [sel 1 0 (lt v d),0] = 1 := by
        rw [hvd,ite_eq_right low]; rfl
      rw [take] at k
      cases j <;> (
        iterate 2 refine Cert.alu _ rfl rfl rfl ?_
        refine Cert.skip (congrArg some ht) ?_
        iterate 2 refine Cert.alu _ rfl rfl rfl ?_
        refine Cert.skip (congrArg some hl) ?_
        iterate 2 refine Cert.alu _ rfl rfl rfl ?_
        refine Cert.skip (congrArg some hn) ?_
        iterate 4 refine Cert.alu _ rfl rfl rfl ?_
        refine Cert.skip (congrArg some (congrArg (fun z => AluOp.apply (.not 1) [z]) flag)) ?_
        iterate 5 refine Cert.alu _ rfl rfl rfl ?_
        refine k _ ?_ rfl rfl (congrArg some flag)
        intro r hr
        simp [Pass.keep,Pass.pick] at hr
        rcases hr with h|h|h|h|h|h|h|h|h|h|h|h <;> first | (subst r; first | rfl | exact rc.symm | exact rd.symm) | rcases h with rfl|rfl <;> rfl)
  · have take : divTake h u v c d = true := by
      unfold divTake; apply decide_eq_true; unfold mag; unfold B at *; omega
    rw [take] at k
    rw [ite_eq_right (by omega : ¬u < c)] at hl
    rw [ite_eq_left (by omega : u ≠ c)] at hn
    cases j <;> (
      iterate 2 refine Cert.alu _ rfl rfl rfl ?_
      refine Cert.skip (congrArg some ht) ?_
      iterate 2 refine Cert.alu _ rfl rfl rfl ?_
      refine Cert.skip (congrArg some hl) ?_
      iterate 2 refine Cert.alu _ rfl rfl rfl ?_
      refine jump code (congrArg some hn) ?_
      iterate 2 refine Cert.alu _ rfl rfl rfl ?_
      refine Cert.skip rfl ?_
      iterate 5 refine Cert.alu _ rfl rfl rfl ?_
      refine k _ ?_ rfl rfl rfl
      intro r hr
      simp [Pass.keep,Pass.pick] at hr
      rcases hr with h|h|h|h|h|h|h|h|h|h|h|h <;> first | (subst r; first | rfl | exact rc.symm | exact rd.symm) | rcases h with rfl|rfl <;> rfl)

private def frame (p a b c d : Nat) (n m : Bool) (i : Nat) (z : QDivState) (s : S) :=
  s.regs 0 = some (p) ∧
  s.regs 1 = some (a) ∧
  s.regs 2 = some (b) ∧
  s.regs 3 = some (c) ∧
  s.regs 4 = some (d) ∧
  s.regs 5 = some (n.toNat) ∧
  s.regs 6 = some (m.toNat) ∧
  s.regs 14 = some (z.err.toNat) ∧
  s.regs 15 = some (i) ∧
  s.regs 17 = some (z.out%B) ∧
  s.regs 18 = some (z.out/B)

private def pack2 (x : Nat) (b1 b2 : Bool) :=
  divInsert (divInsert (x%B) (sel 1 0 b1.toNat)) (sel 1 0 b2.toNat)

private def pack3 (x : Nat) (b1 b2 b3 : Bool) :=
  divInsert (pack2 x b1 b2) (sel 1 0 b3.toNat)

private def step (a b c d i : Nat) (x : QDivState) :=
  divStep (mag c d) (mag a b * B / 2^i % 2) x

variable {p a b c d i : Nat} {n m : Bool} {z x : QDivState}

private theorem pass1 (code : e.code = signedDivBody)
    (ha : a < B) (hb : b < B) (hc : c < B) (hd : d < B) (hi : i ≤ 188)
    (hx : x.rem < B*B) (hf : frame p a b c d n m i z s)
    (r16 : s.regs 16 = some (x.rem/B)) (r11 : s.regs 11 = some (x.rem%B))

    (k : ∀ (t : S) (b1 : Bool), frame p a b c d n m i z t →
      let y := step a b c d (i+3) x
      t.regs 26 = some (y.rem/B) → t.regs 30 = some (y.rem%B) →
      t.regs 19 = some (i+3) → t.regs 32 = some (b1.toNat) →
      y.out = (2*x.out+b1.toNat)%(B*B) → At e cut t 50 tr) :
    At e cut s 19 tr := by
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r14,r15,r17,r18⟩ := hf
  have hh : x.rem/B < B := by unfold B at *; omega
  obtain ⟨eh,el,eo,hu,hv⟩ := div_bit_step a b c d (i+3) x ha hb hc hd (by omega) hx
  have e3 : AluOp.apply (.add 32) [i,3] = i+3 := by
    change (i+3)%2^32 = _; omega
  rw [save r0,save r1,save r2,save r3,save r4,save r5,save r6,save r14,
      save r15,save r17,save r18,save r16,save r11]
  iterate 12 refine Cert.alu _ rfl rfl rfl ?_
  refine restore .first code hc hd hh hu hv rfl rfl rfl rfl ?_ ?_
  · change some (AluOp.apply (.bfi 64) [x.rem%B,AluOp.apply (.and 64)
        [shr (sel a (sel b 0 (AluOp.apply (.setp .gt 32 false) [AluOp.apply (.add 32) [i,3],63]))
          (AluOp.apply (.setp .gt 32 false) [AluOp.apply (.add 32) [i,3],127]))
          (AluOp.apply (.and 32) [AluOp.apply (.add 32) [i,3],63]),1],1,63]) = _
    rw [e3]
    rfl
  intro t same rh rl rb
  refine k t _ ⟨(same 0 (by decide)),
    (same 1 (by decide)),
    (same 2 (by decide)),
    (same 3 (by decide)),
    (same 4 (by decide)),
    (same 5 (by decide)),
    (same 6 (by decide)),
    (same 14 (by decide)),
    (same 15 (by decide)),
    (same 17 (by decide)),
    (same 18 (by decide))⟩
    (rh.trans (congrArg some eh.symm)) (rl.trans (congrArg some el.symm))
    ((same 19 (by decide)).trans (congrArg some e3)) rb eo

private theorem pass2 {b1 : Bool} (code : e.code = signedDivBody)
    (ha : a < B) (hb : b < B) (hc : c < B) (hd : d < B) (hi : i ≤ 188)
    (hx : x.rem < B*B) (hf : frame p a b c d n m i z s)
    (r26 : s.regs 26 = some (x.rem/B)) (r30 : s.regs 30 = some (x.rem%B))
    (r19 : s.regs 19 = some (i+3)) (r32 : s.regs 32 = some (b1.toNat))
    (k : ∀ (t : S) (b2 : Bool), frame p a b c d n m i z t →
      let y := step a b c d (i+2) x
      t.regs 48 = some (y.rem/B) → t.regs 53 = some (y.rem%B) →
      t.regs 41 = some (i+2) → t.regs 32 = some (b1.toNat) → t.regs 55 = some (b2.toNat) →
      y.out = (2*x.out+b2.toNat)%(B*B) → At e cut t 82 tr) :
    At e cut s 50 tr := by
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r14,r15,r17,r18⟩ := hf
  have hh : x.rem/B < B := by unfold B at *; omega
  obtain ⟨eh,el,eo,hu,hv⟩ := div_bit_step a b c d (i+2) x ha hb hc hd (by omega) hx
  have e2 : AluOp.apply (.add 32) [i+3,4294967295] = i+2 := by
    change (i+3+4294967295)%2^32 = _; omega
  have ec : AluOp.apply (.add 32) [i,2] = i+2 := by
    change (i+2)%2^32 = _; omega
  rw [save r0,save r1,save r2,save r3,save r4,save r5,save r6,save r14,
      save r15,save r17,save r18,save r26,save r30,save r19,save r32]
  iterate 13 refine Cert.alu _ rfl rfl rfl ?_
  refine restore .second code hc hd hh hu hv rfl rfl rfl rfl ?_ ?_
  · change some (AluOp.apply (.bfi 64) [x.rem%B,AluOp.apply (.and 64)
        [shr (sel a (sel b 0 (AluOp.apply (.setp .gt 32 false) [AluOp.apply (.add 32) [i+3,4294967295],63]))
          (AluOp.apply (.setp .gt 32 false) [AluOp.apply (.add 32) [i+3,4294967295],127]))
          (AluOp.apply (.and 32) [AluOp.apply (.add 32) [i,2],63]),1],1,63]) = _
    rw [e2,ec]
    rfl
  intro t same rh rl rb
  refine k t _ ⟨(same 0 (by decide)),
    (same 1 (by decide)),
    (same 2 (by decide)),
    (same 3 (by decide)),
    (same 4 (by decide)),
    (same 5 (by decide)),
    (same 6 (by decide)),
    (same 14 (by decide)),
    (same 15 (by decide)),
    (same 17 (by decide)),
    (same 18 (by decide))⟩
    (rh.trans (congrArg some eh.symm)) (rl.trans (congrArg some el.symm))
    ((same 41 (by decide)).trans (congrArg some e2)) (same 32 (by decide)) rb eo

private theorem pass3 {b1 b2 : Bool} (code : e.code = signedDivBody)
    (ha : a < B) (hb : b < B) (hc : c < B) (hd : d < B) (hi : i ≤ 188)
    (hx : x.rem < B*B) (hf : frame p a b c d n m i z s)
    (r48 : s.regs 48 = some (x.rem/B)) (r53 : s.regs 53 = some (x.rem%B))
    (r41 : s.regs 41 = some (i+2)) (r32 : s.regs 32 = some (b1.toNat)) (r55 : s.regs 55 = some (b2.toNat))
    (k : ∀ (t : S) (b3 : Bool), frame p a b c d n m i z t →
      let y := step a b c d (i+1) x
      t.regs 75 = some (y.rem/B) → t.regs 80 = some (y.rem%B) →
      t.regs 67 = some (pack2 z.out b1 b2) → t.regs 82 = some (b3.toNat) →
      y.out = (2*x.out+b3.toNat)%(B*B) → At e cut t 118 tr) :
    At e cut s 82 tr := by
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r14,r15,r17,r18⟩ := hf
  have hh : x.rem/B < B := by unfold B at *; omega
  obtain ⟨eh,el,eo,hu,hv⟩ := div_bit_step a b c d (i+1) x ha hb hc hd (by omega) hx
  have e1 : AluOp.apply (.add 32) [i+2,4294967295] = i+1 := by
    change (i+2+4294967295)%2^32 = _; omega
  have ec : AluOp.apply (.add 32) [i,1] = i+1 := by
    change (i+1)%2^32 = _; omega
  rw [save r0,save r1,save r2,save r3,save r4,save r5,save r6,save r14,
      save r15,save r17,save r18,save r48,save r53,save r41,save r32,save r55]
  iterate 17 refine Cert.alu _ rfl rfl rfl ?_
  refine restore .third code hc hd hh hu hv rfl rfl rfl rfl ?_ ?_
  · change some (AluOp.apply (.bfi 64) [x.rem%B,AluOp.apply (.and 64)
        [shr (sel a (sel b 0 (AluOp.apply (.setp .gt 32 false) [AluOp.apply (.add 32) [i+2,4294967295],63]))
          (AluOp.apply (.setp .gt 32 false) [AluOp.apply (.add 32) [i+2,4294967295],127]))
          (AluOp.apply (.and 32) [AluOp.apply (.add 32) [i,1],63]),1],1,63]) = _
    rw [e1,ec]
    rfl
  intro t same rh rl rb
  refine k t _ ⟨(same 0 (by decide)),
    (same 1 (by decide)),
    (same 2 (by decide)),
    (same 3 (by decide)),
    (same 4 (by decide)),
    (same 5 (by decide)),
    (same 6 (by decide)),
    (same 14 (by decide)),
    (same 15 (by decide)),
    (same 17 (by decide)),
    (same 18 (by decide))⟩
    (rh.trans (congrArg some eh.symm)) (rl.trans (congrArg some el.symm))
    (same 67 (by decide)) rb eo

private theorem pass4 {b1 b2 b3 : Bool} (code : e.code = signedDivBody)
    (ha : a < B) (hb : b < B) (hc : c < B) (hd : d < B) (hi : i ≤ 188)
    (hx : x.rem < B*B) (hf : frame p a b c d n m i z s)
    (r75 : s.regs 75 = some (x.rem/B)) (r80 : s.regs 80 = some (x.rem%B))
    (r67 : s.regs 67 = some (pack2 z.out b1 b2)) (r82 : s.regs 82 = some (b3.toNat))
    (k : ∀ (t : S) (b4 : Bool), frame p a b c d n m i z t →
      let y := step a b c d (i) x
      t.regs 16 = some (y.rem/B) → t.regs 11 = some (y.rem%B) →
      t.regs 92 = some (pack3 z.out b1 b2 b3) → t.regs 103 = some (b4.toNat) →
      y.out = (2*x.out+b4.toNat)%(B*B) → At e cut t 150 tr) :
    At e cut s 118 tr := by
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r14,r15,r17,r18⟩ := hf
  have hh : x.rem/B < B := by unfold B at *; omega
  obtain ⟨eh,el,eo,hu,hv⟩ := div_bit_step a b c d (i) x ha hb hc hd (by omega) hx
  rw [save r0,save r1,save r2,save r3,save r4,save r5,save r6,save r14,
      save r15,save r17,save r18,save r75,save r80,save r67,save r82]
  iterate 13 refine Cert.alu _ rfl rfl rfl ?_
  refine restore .fourth code hc hd hh hu hv rfl rfl rfl rfl ?_ ?_
  · rfl
  intro t same rh rl rb
  refine k t _ ⟨(same 0 (by decide)),
    (same 1 (by decide)),
    (same 2 (by decide)),
    (same 3 (by decide)),
    (same 4 (by decide)),
    (same 5 (by decide)),
    (same 6 (by decide)),
    (same 14 (by decide)),
    (same 15 (by decide)),
    (same 17 (by decide)),
    (same 18 (by decide))⟩
    (rh.trans (congrArg some eh.symm)) (rl.trans (congrArg some el.symm))
    (same 92 (by decide)) rb eo

private def four (a b c d i : Nat) (s : QDivState) :=
  step a b c d i (step a b c d (i+1) (step a b c d (i+2) (step a b c d (i+3) s)))

private theorem iteration (code : e.code = signedDivBody)
    (ha : a < B) (hb : b < B) (hc : c < B) (hd : d < B) (hi : i ≤ 188)
    (hr : z.rem < B*B) (ho : z.out < B*B) (hf : frame p a b c d n m i z s)
    (rh : s.regs 16 = some (z.rem/B)) (rl : s.regs 11 = some (z.rem%B))
    (k : ∀ t : S, let y := four a b c d i z
      frame p a b c d n m i y t → t.regs 16 = some (y.rem/B) →
      t.regs 11 = some (y.rem%B) → t.regs 127 = some y.err.toNat → At e cut t 181 tr) :
    At e cut s 19 tr := by
  refine pass1 code ha hb hc hd hi hr hf rh rl ?_
  intro t b1 f1 y1 h1 l1 r19 r32 o1
  refine pass2 (x := y1) code ha hb hc hd hi (div_step_bounds _ _ _).1 f1 h1 l1 r19 r32 ?_
  intro t b2 f2 y2 h2 l2 r41 r32 r55 o2
  refine pass3 (x := y2) code ha hb hc hd hi (div_step_bounds _ _ _).1 f2 h2 l2 r41 r32 r55 ?_
  intro t b3 f3 y3 h3 l3 r67 r82 o3
  refine pass4 (x := y3) code ha hb hc hd hi (div_step_bounds _ _ _).1 f3 h3 l3 r67 r82 ?_
  intro t b4 f4 y4 h4 l4 r92 r103 o4
  obtain ⟨lo,high,er,flag⟩ := div_pack (s0 := z) (s1 := y1) (s2 := y2) (s3 := y3) (s4 := y4)
    (b1 := b1) (b2 := b2) (b3 := b3) (b4 := b4) ho o1 o2 o3 o4 rfl rfl rfl rfl
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r14,r15,r17,r18⟩ := f4
  rw [save r0,save r1,save r2,save r3,save r4,save r5,save r6,save r14,save r15,
      save r17,save r18,save h4,save l4,save r92,save r103]
  iterate 31 refine Cert.alu _ rfl rfl rfl ?_
  exact k _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some flag,rfl,congrArg some lo,
    congrArg some high⟩ rfl rfl (congrArg some er)

private def inv (p a b c d : Nat) (n m : Bool) (j : Nat × QDivState) (s : S) :=
  j.1 ≤ 47 ∧ j.2.rem < B*B ∧ j.2.out < B*B ∧ s.pc = 19 ∧
  frame p a b c d n m (4*j.1) j.2 s ∧ s.regs 16 = some (j.2.rem/B) ∧ s.regs 11 = some (j.2.rem%B)

private def trace (p a b c d : Nat) (n m : Bool) (j : Nat × QDivState) :=
  divStores p n m (divRun (mag a b*B) (mag c d) (4*j.1+4) j.2)

private theorem sign (n m : Bool) (x : Nat) (hx : x < B*B) :
    sel 1 0 (AluOp.apply (.and 1)
      [AluOp.apply (.xor 1) [AluOp.apply (.setp .ne 64 true) [n.toNat,0],
        AluOp.apply (.setp .ne 64 true) [m.toNat,0]],
       AluOp.apply (.setp .ne 64 true) [AluOp.apply (.or 64) [x%B,x/B],0]]) =
    ((n ^^ m) && decide (x ≠ 0)).toNat := by
  have h : x%B ||| x/B < B := Nat.or_lt_two_pow (Nat.mod_lt _ (by decide : 0 < B)) (by unfold B at *; omega)
  have hz : x%B ||| x/B = 0 ↔ x = 0 := by rw [Nat.or_eq_zero_iff]; unfold B; omega
  have nz := (compare h (by decide : 0 < B)).2
  have hv : AluOp.apply (.or 64) [x%B,x/B] = x%B ||| x/B := Nat.mod_eq_of_lt h
  simp only [hv,nz,Ne,hz]
  cases n <;> cases m <;> by_cases h0 : x = 0 <;> simp [h0,sel,AluOp.apply,Cmp.on,Cmp.test,toInt]

private theorem finish (hf : frame p a b c d n m 0 z s) (ho : z.out < B*B)
    (r127 : s.regs 127 = some z.err.toNat) :
    At e (fun _ => False) s 181 (divStores p n m z) := by
  obtain ⟨r0,_,_,_,_,r5,r6,_,r15,r17,r18⟩ := hf
  rw [save r0,save r5,save r6,save r15,save r17,save r18,save r127]
  iterate 3 refine Cert.alu _ rfl rfl rfl ?_
  refine Cert.skip rfl ?_
  iterate 7 refine Cert.alu _ rfl rfl rfl ?_
  have hb : AluOp.apply (.cvt 64 32 false) [z.err.toNat] = z.err.toNat := by cases z.err <;> rfl
  unfold divStores
  rw [← sign n m z.out ho]
  refine Cert.store _ rfl rfl (Cert.store _ rfl rfl (Cert.alu _ rfl rfl rfl
    (Cert.store _ rfl rfl (Cert.alu _ rfl rfl rfl (Cert.store _ rfl (congrArg some hb) (Cert.stop rfl))))))

private theorem countBack (i : Nat) (lo : 0 < i) (hi : i ≤ 188) :
    AluOp.apply (.setp .ne 32 true) [i,0] = 1 := by
  simp [AluOp.apply,Cmp.on,Cmp.test,toInt]
  split_ifs <;> omega

private theorem countDec (i j : Nat) (eq : i = j + 4) (hi : i ≤ 188) :
    AluOp.apply (.add 32) [i,4294967292] = j := by
  change (i+4294967292)%2^32 = _
  omega

private theorem back {j : Nat} (hj : j+1 ≤ 47) (hr : z.rem < B*B) (ho : z.out < B*B)
    (f : frame p a b c d n m (4*(j+1)) z s)
    (rh' : s.regs 16 = some (z.rem/B)) (rl' : s.regs 11 = some (z.rem%B)) :
    At e (boundary (inv p a b c d n m (j,z))) s 181 [] := by
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r14,r15,r17,r18⟩ := f
  refine Cert.alu [4*(j+1),4294967292] (by simp [TState.val,r15]) rfl rfl ?_
  rw [countDec _ (4*j) (by omega) (by omega)]
  refine Cert.alu [4*(j+1),0] (by simp [TState.val,TState.adv,TState.set,r15]) rfl rfl ?_
  rw [countBack _ (by omega) (by omega)]
  refine Cert.alu [4*j] rfl rfl rfl ?_
  refine Cert.take rfl (Cert.reached (Or.inl ?_))
  exact ⟨by change j ≤ 47; omega,hr,ho,rfl,
    ⟨r0,r1,r2,r3,r4,r5,r6,r14,rfl,r17,r18⟩,rh',rl'⟩

private theorem traceEq (j : Nat) (z : QDivState) :
    trace p a b c d n m (j,z) =
      divStores p n m (divRun (mag a b*B) (mag c d) (4*j) (four a b c d (4*j) z)) := by
  unfold trace four step
  simp only [divRun]

private theorem loop (code : e.code = signedDivBody)
    (ha : a < B) (hb : b < B) (hc : c < B) (hd : d < B) :
    LoopRefines e (inv p a b c d n m) Prod.fst (trace p a b c d n m) := by
  constructor
  rintro ⟨j,z⟩ s hf ⟨hj,hr,ho,pc,fr,rh,rl⟩ ok
  have at19 : e.code.drop s.pc = signedDivBody.drop 19 := by rw [code,pc]
  let y := four a b c d (4*j) z
  have hy : y.rem < B*B ∧ y.out < B*B := div_step_bounds _ _ _
  have rest : trace p a b c d n m (j,z) =
      divStores p n m (divRun (mag a b*B) (mag c d) (4*j) y) := traceEq j z
  cases j with
  | zero =>
    left
    rw [rest] at ok ⊢
    refine segmentCert ?_ at19 hf ok
    refine iteration code ha hb hc hd (by change 0 ≤ 188; decide) hr ho fr rh rl ?_
    intro t y' f _ _ r127
    exact finish f hy.2 r127
  | succ j =>
    right
    refine ⟨(j,y),[],Nat.lt_succ_self _,?_,?_⟩
    · rw [rest, Nat.mul_succ]; rfl
    refine segmentCert ?_ at19 hf (by simp)
    refine iteration code ha hb hc hd (by dsimp; omega) hr ho fr rh rl ?_
    intro t y' f rh' rl' _
    exact back hj hy.1 hy.2 f rh' rl'

private theorem zeroBit {x : Nat} (hx : x < B) :
    AluOp.apply (.setp .eq 64 true) [x,0] = (decide (x = 0)).toNat := by
  unfold B at hx
  simp [AluOp.apply,Cmp.on,Cmp.test,toInt,Bool.toNat]
  split_ifs <;> omega

private theorem initFlag (e f : Bool) (hc : c < B) (hd : d < B) :
    AluOp.apply (.or 1)
      [AluOp.apply (.setp .eq 64 true) [AluOp.apply (.or 64) [d,c],0],
       AluOp.apply (.setp .ne 64 true) [AluOp.apply (.or 64) [f.toNat,e.toNat],0]] =
      (e || f || decide (mag c d = 0)).toNat := by
  have h := Nat.or_lt_two_pow hd hc
  have hz : d ||| c = 0 ↔ mag c d = 0 := by rw [Nat.or_eq_zero_iff]; unfold mag B; omega
  have eq : AluOp.apply (.setp .eq 64 true) [AluOp.apply (.or 64) [d,c],0] =
      (decide (mag c d = 0)).toNat := by
    rw [show AluOp.apply (.or 64) [d,c] = d ||| c from Nat.mod_eq_of_lt h,zeroBit h]
    simp only [hz]
  rw [eq]
  cases decide (mag c d = 0) <;> cases e <;> cases f <;> rfl

end Division
open Division

/-- The exact signed division trace. The loop counter falls by four until
    all 192 input bits have contributed, including the zero-divisor path. -/
theorem signed_div (p a b c d : Nat) (n m e f : Bool)
    (ha : a < B) (hb : b < B) (hc : c < B) (hd : d < B) :
    Refines signedDivBody (qArgs p a b c d n m e f ++
      (if mag c d = 0 then qStores p (B-1) (B-1) (n ^^ m).toNat 1
       else qOutput p ((qNumerator (mag a b) n * (B : Int)).tdiv (qNumerator (mag c d) m)) (e || f))) := by
  rw [← div_stores_192 p (mag a b) (mag c d) n m e f
    (by unfold mag; unfold B at *; omega) (by unfold mag; unfold B at *; omega)]
  intro env code he ok
  let z : QDivState := ⟨0,0,e || f || decide (mag c d = 0)⟩
  have start : Path env (boundary (inv p a b c d n m (47,z))) env.start (qArgs p a b c d n m e f) := by
    refine prefixCert ?_ code he (fun r h => ok _ (List.mem_append_left _ h))
    iterate 9 refine Cert.load rfl ?_
    iterate 10 refine Cert.alu _ rfl rfl rfl ?_
    refine Cert.reached (Or.inl ⟨by change 47 ≤ 47; decide,by change 0 < B*B; decide,by change 0 < B*B; decide,?_,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some (initFlag e f hc hd),rfl,
        by change some 0 = some (0%B); decide,by change some 0 = some (0/B); decide⟩,
        by change some 0 = some (0/B); decide,by change some 0 = some (0%B); decide⟩)
    change env.entry + 19 = 19
    rw [he]
  exact start.resume fun s hf h => (loop code ha hb hc hd).run (47,z) s hf h
    (fun r hr => ok _ (List.mem_append_right _ hr))

#print axioms signed_div
end ExpLUT
