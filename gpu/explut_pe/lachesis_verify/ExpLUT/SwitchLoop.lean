import ExpLUT.SwitchEntry

/-! Induction over every tower, including the live pointer registers,
the counter branch and both sets of unrolled output transfers. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
namespace Switch

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl

private theorem nextRound {p : Lane} {s u : S} {j : Nat} (ok : p.Ready) (hj : j < p.L)
    (state : p.AtRound j s)
    (keep : ∀ (r : Nat), r < 189 → r ≠ 188 → r ≠ 187 → r ≠ 186 → r ≠ 185 → r ≠ 184 →
      r ≠ 15 → r ≠ 8 → u.regs r = s.regs r)
    (a : u.regs 8 = some (add (p.ptr j 8) 128))
    (b : u.regs 15 = some (add (p.ptr j 15) 512))
    (c : u.regs 184 = some (add (p.ptr j 184) 128))
    (d : u.regs 186 = some (add (p.ptr j 186) 16))
    (f : u.regs 187 = some (add (p.ptr j 187) 8))
    (g : u.regs 185 = some (j+1)) :
    p.AtRound (j+1) u := by
  obtain ⟨start,offset,_,base⟩ := state
  refine ⟨(keep 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans start,
    (keep 182 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans offset,g,?_⟩
  have ring := ok.ring
  have src := ok.src
  unfold bytes at src
  unfold B at ring src
  intro r hr ne
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|⟨i,hi,rfl⟩
  · rw [a]; simp [Lane.ptr,add,depot,AluOp.apply]
    rcases ok.shape with h|h <;> omega
  · rw [b]; simp [Lane.ptr,add,AluOp.apply]
    rcases ok.shape with h|h <;> omega
  · rw [c]; simp [Lane.ptr,add,AluOp.apply]
    rcases ok.shape with h|h <;> omega
  · rw [d]; simp [Lane.ptr,add,AluOp.apply]
    rcases ok.shape with h|h <;> omega
  · rw [f]; simp [Lane.ptr,add,AluOp.apply]
    rcases ok.shape with h|h <;> omega
  · contradiction
  · rw [keep (31+10*i) (by omega) ne (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega),base _ (by unfold pointer; exact .inr (.inr
        (.inr (.inr (.inr (.inr ⟨i,hi,rfl⟩))))) ) ne]
    simp only [Lane.ptr]
    split_ifs <;> first | rfl | omega

private theorem roundCert {p : Lane} {s : S} {e : E} {j : Nat} {rest}
    (ok : p.Ready) (hj : j < p.L) (state : p.AtRound j s)
    (again : ∀ t, j+1 < p.L → p.AtRound (j+1) t →
      Cert e (fun _ => False) t (e.code.drop 190) rest)
    (done : ∀ t, j+1 = p.L → p.AtRound (j+1) t →
      Cert e (fun _ => False) t (finish p.L) rest) :
    Cert e (fun _ => False) s (loop p.L ++ finish p.L) (p.roundAt j ++ rest) := by
  have start := state.1
  rw [loop,List.cons_append,List.append_assoc,Lane.roundAt]
  lowerALU
  rw [show AluOp.apply (.add 64) [depot,bytes p.L] = scratch p.L by
    rcases ok.shape with h|h <;> rw [h] <;> rfl]
  refine switch_chain (ok.good j hj) ?_ (switch_scheduled ok.shape).1 ?_
  · intro r hr
    by_cases eq : r = 188
    · subst r; rfl
    · simp only [nextReg,peek eq,state.2.2.2 r hr eq]
  intro t _ old next
  have bases : ∀ r, pointer r → r ≠ 188 → t.regs r = some (p.ptr j r) := by
    intro r hr ne
    rw [old r (by unfold pointer at hr; rcases hr with h|h|h|h|h|h|⟨i,hi,h⟩ <;> omega)]
    simp only [nextReg,peek ne,state.2.2.2 r hr ne]
  have counter : t.regs 185 = some j := (old 185 (by decide)).trans state.2.2.1
  have a := bases 8 (.inl rfl) (by decide)
  have c := bases 184 (.inr (.inr (.inl rfl))) (by decide)
  have d := bases 186 (.inr (.inr (.inr (.inl rfl)))) (by decide)
  have f := bases 187 (.inr (.inr (.inr (.inr (.inl rfl))))) (by decide)
  have keep := And.intro old True.intro
  clear old bases
  have large : 189 ≤ nextPtr p.L ∧ nextPtr p.L < 1647 := by unfold nextPtr; split <;> decide
  simp only [advance,List.cons_append,List.nil_append]
  iterate 5 lowerALU
  rw [show AluOp.apply (.add 32) [j,1] = j+1 by
    change (j+1)%2^32 = _
    rcases ok.shape with h|h <;> omega]
  iterate 2 lowerALU
  by_cases test : j+1 < p.L
  · apply Cert.take
    · simp [TState.adv,TState.set,AluOp.apply,Cmp.on,Cmp.test]
      rcases ok.shape with h|h <;> omega
    apply again _ test
    refine nextRound ok hj state ?_ rfl rfl rfl rfl rfl rfl
    intro r hr ne n7 n6 n5 n4 n15 n8
    simp only [TState.adv,TState.set,ne,n7,n6,n5,n4,n15,n8,show r ≠ 1647 by omega,
      ite_false,keep.1 r hr]
  · apply Cert.skip
    · simp [TState.adv,TState.set,AluOp.apply,Cmp.on,Cmp.test]
      rcases ok.shape with h|h <;> omega
    apply done _ (by omega)
    refine nextRound ok hj state ?_ rfl rfl rfl rfl rfl rfl
    intro r hr ne n7 n6 n5 n4 n15 n8
    simp (disch := omega) only [nextReg,peek,keep.1 r hr]

private theorem rounds {p : Lane} {s : S} {e : E} {j n : Nat}
    (ok : p.Ready) (hc : e.code = code p.L) (hj : j+n+1 = p.L) (state : p.AtRound j s)
    (cont : ∀ t, p.AtRound p.L t → Cert e (fun _ => False) t (finish p.L) p.final) :
    Cert e (fun _ => False) s (loop p.L ++ finish p.L) (unroll p.roundAt j (n+1) ++ p.final) := by
  induction n generalizing j s with
  | zero =>
    rw [unroll,unroll,List.append_nil]
    exact roundCert ok (by omega) state (fun _ h => by omega) (fun t eq st => cont t (eq ▸ st))
  | succ n ih =>
    rw [unroll,List.append_assoc]
    refine roundCert ok (by omega) state ?_ (fun _ h => by omega)
    intro t _ st
    rw [hc,(switch_code ok.shape).2.1]
    exact ih (by omega) st


def Lane.Loaded (p : Lane) (i : Nat) (s : S) :=
  s.regs 182 = some p.offset ∧ s.regs 1649 = some p.dst ∧ s.regs 1650 = some depot ∧
  ∀ j < i, s.regs (1651+j) = some (p.output j)

private theorem loads {p : Lane} {s : S} {e : E} {tail rest} {i n : Nat}
    (ok : p.Ready) (left : i+n = words p.L) (state : p.Loaded i s)
    (cont : ∀ t, p.Loaded (words p.L) t → Cert e (fun _ => False) t tail rest) :
    Cert e (fun _ => False) s (unroll reload i n ++ tail) (unroll p.readAt i n ++ rest) := by
  induction n generalizing i s with
  | zero => exact cont s (by simpa [← left] using state)
  | succ n ih =>
    obtain ⟨off,dst,base,old⟩ := state
    rw [unroll,unroll]
    simp only [reload,Lane.readAt,List.cons_append,List.nil_append]
    apply Cert.load
    · simp [TState.val,base,ofInt,depot]
      unfold words at left
      rcases ok.shape with h|h <;> omega
    apply ih (by omega)
    refine ⟨by simp [TState.adv,TState.set,off,show 182 ≠ 1651+i by omega],
      by simp [TState.adv,TState.set,dst,show 1649 ≠ 1651+i by omega],
      by simp [TState.adv,TState.set,base,show 1650 ≠ 1651+i by omega],?_⟩
    intro j hj
    by_cases eq : j = i
    · subst j; simp [TState.adv,TState.set]
    · simp [TState.adv,TState.set,eq,old j (by omega)]

private theorem stores {p : Lane} {s : S} {e : E} {i n : Nat}
    (ok : p.Ready) (left : i+n = words p.L)
    (base : s.regs (1651+words p.L) = some (p.dst+p.offset))
    (loaded : ∀ j < words p.L, s.regs (1651+j) = some (p.output j)) :
    Cert e (fun _ => False) s (unroll (store p.L) i n ++ [(none,.exit),(none,.exit)])
      (unroll p.storeAt i n) := by
  induction n generalizing i s with
  | zero => exact Cert.stop rfl
  | succ n ih =>
    have bound : p.output i < B := by
      unfold Lane.output
      split
      next h =>
        have good := ok.good (i/16) (by omega)
        have small := ((switch_bounds good).2.2 (i%16)).2
        have := good.2.1
        omega
      next => decide
    rw [unroll,unroll]
    simp only [store,Lane.storeAt,List.cons_append,List.nil_append]
    rw [show Access.write (p.dst+p.offset+8*i) (p.output i) =
      .write (p.dst+p.offset+8*i) (p.output i % B) by rw [Nat.mod_eq_of_lt bound]]
    apply Cert.store (p.output i)
    · have dst := ok.dst
      unfold words at left
      unfold bytes B at dst
      simp [TState.val,base,ofInt]
      omega
    · exact loaded i (by omega)
    · exact ih (by omega) base loaded

private theorem finishCert {p : Lane} {s : S} {e : E} (ok : p.Ready)
    (state : p.AtRound p.L s) :
    Cert e (fun _ => False) s (finish p.L) p.final := by
  have base := state.1
  have off := state.2.1
  simp only [finish,Lane.final,List.append_assoc,List.cons_append,List.nil_append]
  apply Cert.load rfl
  iterate 2 lowerALU
  refine loads ok (by omega) ⟨off,rfl,rfl,by simp⟩ ?_
  intro t ht
  obtain ⟨offset,dst,_,all⟩ := ht
  lowerALU
  apply stores ok (by omega)
  · simp [TState.adv,TState.set,AluOp.apply]
    have h := ok.dst
    unfold bytes B at h
    rcases ok.shape with h|h <;> omega
  · intro j hj
    simp [TState.adv,TState.set,show j ≠ words p.L by omega,all j hj]

private theorem lengthUnroll {α} {f : Nat → List α} (i n c : Nat)
    (len : ∀ j, (f j).length = c) : (unroll f i n).length = n*c := by
  induction n generalizing i with
  | zero => simp [unroll]
  | succ n ih => rw [unroll,List.length_append,len,ih,Nat.succ_mul,Nat.add_comm]

end Switch
open Switch

theorem switch_active {p : Lane} {e : E} (ok : p.Ready) (hc : e.code = code p.L)
    (h0 : e.initial 0 = some 32) (h1 : e.initial 1 = some (p.i/32))
    (h2 : e.initial 2 = some (p.i%32)) :
    Cert e (fun _ => False) e.start (code p.L) p.trace := by
  apply switch_entry ok hc h0 h1 h2
  intro s st
  have h : 0 + (p.L-1) + 1 = p.L := by rcases ok.shape with h|h <;> omega
  have go := rounds ok hc h st (fun _ r => finishCert (e := e) ok r)
  rw [show p.L - 1 + 1 = p.L by omega] at go
  exact go

theorem switch_length {p : Lane} (shape : p.L = 4 ∨ p.L = 7) :
    p.trace.length = 5 + 217*p.L := by
  have len : ∀ j, (p.roundAt j).length = 121 := by
    intro j
    unfold Lane.roundAt
    rcases shape with h|h <;> rw [h] <;> rfl
  simp only [Lane.trace,Lane.final,List.length_append,List.length_cons,
    lengthUnroll (f := p.roundAt) 0 p.L 121 len,
    lengthUnroll (f := clearAt) 0 (Switch.words p.L) 1 (fun _ => rfl),
    lengthUnroll (f := p.readAt) 0 (Switch.words p.L) 1 (fun _ => rfl),
    lengthUnroll (f := p.storeAt) 0 (Switch.words p.L) 1 (fun _ => rfl),
    Lane.args,List.length_nil]
  unfold Switch.words
  omega

#print axioms switch_active
#print axioms switch_length
end ExpLUT
