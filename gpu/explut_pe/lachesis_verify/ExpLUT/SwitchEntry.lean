import ExpLUT.SwitchCode

/-! The guard, clearing loop and all 16 bit-reversed gather addresses
of the production switch entry. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
namespace Switch

set_option linter.unusedSimpArgs false

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl

def Lane.Basic (p : Lane) (s : S) :=
  s.regs 3 = some depot ∧ s.regs 8 = some depot ∧ s.regs 9 = some (scratch p.L) ∧
  s.regs 15 = some p.ring ∧ s.regs 16 = some p.src ∧ s.regs 17 = some p.i ∧
  s.regs 18 = some p.k

def Lane.Clearing (p : Lane) (i : Nat) (s : S) :=
  p.Basic s ∧ s.regs 19 = some 0 ∧ s.regs 20 = some (depot+8*i) ∧ s.regs 21 = some i

def Lane.Slots (p : Lane) (n : Nat) (s : S) :=
  p.Basic s ∧ s.regs 26 = some 60 ∧ ∀ i < n, s.regs (31+10*i) = some (p.slotAddr i)

def Lane.AtRound (p : Lane) (j : Nat) (s : S) :=
  s.regs 3 = some depot ∧ s.regs 182 = some p.offset ∧ s.regs 185 = some j ∧
    ∀ r, pointer r → r ≠ 188 → s.regs r = some (p.ptr j r)

private theorem cvt {x : Nat} (hx : x < 2^31) :
    AluOp.apply (.cvt 64 32 true) [x] = x := by
  simp [AluOp.apply,toInt,ofInt]
  split_ifs <;> omega

private theorem char {i n : Nat} (hi : i < 2^31) (hn : n < 2^31) :
    AluOp.apply (.setp .ge 32 true) [i,n] = if i < n then 0 else 1 := by
  simp [AluOp.apply,Cmp.on,Cmp.test,toInt]
  split_ifs <;> omega

private theorem mad {i : Nat} (hi : i < 2^31) :
    AluOp.apply (.madLo 32) [i/32,32,i%32] = i := by
  change (i/32*32+i%32) % 2^32 = _
  omega

private theorem slotBound (i k : Nat) : sourceSlot i 16 k < 16 := by
  change reverseLoop 4 _ 0 < 16
  simp only [reverseLoop]
  omega

private theorem slotAddr {p : Lane} (ok : p.Ready) (i : Nat) :
    add (scratch p.L) (shl (slot i p.k 4) 3) = p.slotAddr i := by
  have hk : p.k < 32 := (ok.good 0 (by rcases ok.shape with h|h <;> omega)).2.2.2.1
  rw [slot_eq i p.k 4 (by decide) hk]
  change (scratch p.L + ((sourceSlot i 16 p.k <<< 3) % B)) % B = scratch p.L + 8*sourceSlot i 16 p.k
  rw [Nat.shiftLeft_eq]
  have := slotBound i p.k
  unfold scratch bytes B depot
  rcases ok.shape with h|h <;> omega

private theorem firstAddr {p : Lane} (ok : p.Ready) :
    add (scratch p.L) (shl (bitrev (shr p.k 1) 4) 3) = p.slotAddr 0 := by
  have hk : p.k < 32 := (ok.good 0 (by rcases ok.shape with h|h <;> omega)).2.2.2.1
  rw [← slotAddr ok 0,slot]
  have zero : AluOp.apply (.or 64) [shl (bitrev 0 4) 1,1] = 1 := by decide +kernel
  rw [zero,show lo 1 p.k = p.k by simp [lo,AluOp.apply]; omega]

private theorem value60 :
    AluOp.apply (.sub 32) [64,AluOp.apply (.bfind 32 false true) [134217728]] = 60 := by
  decide +kernel

private theorem nextSlot {p : Lane} {s : S} {e : E} {tail rest} {i : Nat}
    (ok : p.Ready) (lo : 1 ≤ i) (hi : i < 16) (slots : p.Slots i s)
    (cont : ∀ t, p.Slots (i+1) t → Cert e (fun _ => False) t tail rest) :
    Cert e (fun _ => False) s (otherSlot i ++ tail) rest := by
  obtain ⟨basic,bits,old⟩ := slots
  have base := basic.2.2.1
  have key := basic.2.2.2.2.2.2
  simp only [otherSlot,List.cons_append,List.nil_append]
  iterate 10 lowerALU
  apply cont
  refine ⟨?_,?_,?_⟩
  · unfold Lane.Basic
    simp (disch := omega) only [nextReg,peek]
    exact basic
  · simp (disch := omega) only [nextReg,peek,bits]
  · intro j hj
    by_cases eq : j = i
    · subst j
      rw [show 31+10*i = 22+10*i+9 by omega]
      simp only [TState.adv,TState.set,ite_true]
      exact congrArg some (slotAddr ok i)
    · simp (disch := omega) only [nextReg,peek,old j (by omega)]

private theorem allSlots {p : Lane} {s : S} {e : E} {tail rest} {i n : Nat}
    (ok : p.Ready) (lo : 1 ≤ i) (hi : i+n = 16) (slots : p.Slots i s)
    (cont : ∀ t, p.Slots 16 t → Cert e (fun _ => False) t tail rest) :
    Cert e (fun _ => False) s (unroll otherSlot i n ++ tail) rest := by
  induction n generalizing i s with
  | zero => exact cont s (by simpa [← hi] using slots)
  | succ n ih =>
    rw [unroll,List.append_assoc]
    exact nextSlot ok lo (by omega) slots (fun _ step => ih (by omega) (by omega) step)

private theorem pointerZero {p : Lane} {s : S} (ok : p.Ready)
    (slots : p.Slots 16 s) {u : S}
    (offset : u.regs 182 = some p.offset)
    (source : u.regs 184 = some (add (add p.src p.offset) 64))
    (counter : u.regs 185 = some 0)
    (inv : u.regs 186 = some p.ring) (primes : u.regs 187 = some p.ring)
    (keep : ∀ (i : Nat), i < 182 → u.regs i = s.regs i) :
    p.AtRound 0 u := by
  obtain ⟨basic,_,all⟩ := slots
  refine ⟨(keep _ (by decide)).trans basic.1,offset,counter,?_⟩
  intro r hr ne
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|⟨i,hi,rfl⟩
  · exact (keep _ (by decide)).trans basic.2.1
  · exact (keep _ (by decide)).trans basic.2.2.2.1
  · have ha : add (add p.src p.offset) 64 = p.src+p.offset+64 := by
      have := ok.src
      unfold bytes at this
      change ((p.src + p.offset)%B+64)%B = _
      unfold B at this ⊢
      rcases ok.shape with h|h <;> omega
    rw [source,ha]; rfl
  · exact inv
  · exact primes
  · contradiction
  · rw [keep (31+10*i) (by omega),all i hi]
    simp only [Lane.ptr]
    split_ifs <;> first | omega | rw [show (31+10*i-31)/10 = i by omega]

private theorem setupCert {p : Lane} {s : S} {e : E} {tail rest}
    (ok : p.Ready) (basic : p.Basic s)
    (cont : ∀ t, p.AtRound 0 t → Cert e (fun _ => False) t tail rest) :
    Cert e (fun _ => False) s (setup p.L ++ tail) rest := by
  have key := basic.2.2.2.2.2.2
  have base := basic.2.2.1
  rw [setup,List.append_assoc,List.append_assoc]
  simp only [firstSlot,List.cons_append,List.nil_append]
  iterate 9 lowerALU
  refine allSlots ok (by decide) (by decide) ?_ ?_
  · refine ⟨?_,?_,?_⟩
    · simpa [Lane.Basic,TState.adv,TState.set] using basic
    · exact congrArg some value60
    · intro i hi
      have : i = 0 := by omega
      subst i
      simp only [TState.adv,TState.set,show 31+10*0 = 31 by decide,ite_true]
      change some (add (scratch p.L) (shl (shr (AluOp.apply (.brev 64) [shr p.k 1])
        (AluOp.apply (.sub 32) [64,AluOp.apply (.bfind 32 false true) [134217728]])) 3)) = _
      rw [value60]
      exact congrArg some (firstAddr ok)
  intro t ht
  have src := ht.1.2.2.2.2.1
  have index := ht.1.2.2.2.2.2.1
  have ring := ht.1.2.2.2.1
  have bound : p.offset < B := by
    have h := ok.src
    unfold bytes at h
    rcases ok.shape with h|h <;> omega
  simp only [bases,List.cons_append,List.nil_append]
  split
  next shape =>
    have shift : AluOp.apply (.shl 64) [p.i,10] = p.offset := by
      change (p.i <<< 10)%B = _
      rw [Nat.shiftLeft_eq]
      rw [Lane.offset,shape,bytes] at bound ⊢
      exact Nat.mod_eq_of_lt bound
    lowerALU
    rw [shift]
    iterate 5 lowerALU
    apply cont
    refine pointerZero ok ht rfl rfl rfl rfl rfl ?_
    intro i hi
    simp (disch := omega) only [nextReg,peek]
  next =>
    have mul : AluOp.apply (.mulLo 64) [p.i,bytes p.L] = p.offset := Nat.mod_eq_of_lt bound
    lowerALU
    rw [mul]
    iterate 5 lowerALU
    apply cont
    refine pointerZero ok ht rfl rfl rfl rfl rfl ?_
    intro i hi
    simp (disch := omega) only [nextReg,peek]


private theorem clearStep {p : Lane} {s : S} {e : E} {rest} {i n : Nat}
    (ok : p.Ready) (hc : e.code = code p.L) (left : i + n + 1 = words p.L)
    (state : p.Clearing i s)
    (cont : ∀ t, p.Basic t → Cert e (fun _ => False) t (setup p.L ++ (loop p.L ++ finish p.L)) rest) :
    Cert e (fun _ => False) s (clear p.L ++ (setup p.L ++ (loop p.L ++ finish p.L)))
      (unroll clearAt i (n+1) ++ rest) := by
  induction n generalizing i s with
  | _ =>
    obtain ⟨basic,zero,addr,index⟩ := state
    have maxlen : words p.L ≤ 224 := by
      unfold words
      rcases ok.shape with h|h <;> omega
    have bound : i < 224 := by
      unfold words at left
      rcases ok.shape with h|h <;> omega
    rw [unroll]
    simp only [clear,clearAt,List.cons_append,List.nil_append]
    apply Cert.localPair 0 0
    · simp [TState.val,addr,address,ofInt,depot]
      omega
    · exact zero
    · exact zero
    lowerALU
    rw [show AluOp.apply (.add 64) [depot+8*i,8] = depot+8*(i+1) by
      change (depot+8*i+8) % 2^64 = _
      unfold depot
      omega]
    lowerALU
    rw [show AluOp.apply (.add 32) [i,1] = i+1 by
      change (i+1)%2^32 = _
      omega]
    lowerALU
    first
    | apply Cert.skip
      · simp [TState.adv,TState.set,AluOp.apply,Cmp.on,Cmp.test]
      · simp only [unroll,List.nil_append]
        apply cont
        simpa [Lane.Basic,TState.adv,TState.set] using basic
    | apply Cert.take
      · simp [TState.adv,TState.set,AluOp.apply,Cmp.on,Cmp.test]
        omega
      · rw [hc,(switch_code ok.shape).1]
        rename_i n ih
        refine ih (i := i+1) (by omega) ?_
        exact ⟨by simpa [Lane.Basic,TState.adv,TState.set] using basic,zero,rfl,rfl⟩

private theorem guardCert {p : Lane} {s : S} {e : E} {tail rest}
    (hi : p.i < 2^31) (hn : p.count < 2^31) (hc : e.code = code p.L)
    (shape : p.L = 4 ∨ p.L = 7)
    (h0 : s.regs 0 = some 32) (h1 : s.regs 1 = some (p.i/32)) (h2 : s.regs 2 = some (p.i%32))
    (cont : ∀ t : S, p.i < p.count → t.regs 3 = some depot →
      t.regs 5 = some p.k → t.regs 6 = some p.src → t.regs 7 = some p.ring →
      t.regs 8 = some depot → t.regs 9 = some (scratch p.L) → t.regs 13 = some p.i →
      Cert e (fun _ => False) t tail rest)
    (early : p.count ≤ p.i → rest = []) :
    Cert e (fun _ => False) s (head p.L ++ tail) (p.args ++ rest) := by
  simp only [head,Lane.args,List.cons_append,List.nil_append]
  lowerALU
  iterate 4 (apply Cert.load rfl)
  iterate 6 lowerALU
  simp only [show ∀ x, AluOp.apply .mov [x] = x from fun _ => rfl]
  rw [mad hi]
  lowerALU
  rw [char hi hn]
  split
  next h =>
    apply Cert.skip rfl
    refine cont _ h rfl rfl rfl rfl rfl ?_ rfl
    rcases shape with h|h <;> rw [h] <;> rfl
  next h =>
    rw [early (by omega)]
    exact Cert.early rfl rfl (by rw [hc]; exact (switch_code shape).2.2.1)

end Switch
open Switch

theorem switch_entry {p : Lane} {e : E} (ok : p.Ready) (hc : e.code = code p.L)
    (h0 : e.initial 0 = some 32) (h1 : e.initial 1 = some (p.i/32))
    (h2 : e.initial 2 = some (p.i%32))
    (cont : ∀ s, p.AtRound 0 s → Cert e (fun _ => False) s (loop p.L ++ finish p.L)
      (unroll p.roundAt 0 p.L ++ p.final)) :
    Cert e (fun _ => False) e.start (code p.L) p.trace := by
  have hi := Nat.lt_trans ok.active ok.count
  have hk : p.k < 2^31 := by
    have h : p.k < 32 := (ok.good 0 (by rcases ok.shape with h|h <;> omega)).2.2.2.1
    omega
  simp only [code,Lane.trace,List.append_assoc]
  apply guardCert hi ok.count hc ok.shape h0 h1 h2 _ (fun h => by have := ok.active; omega)
  intro s _ h3 h5 h6 h7 h8 h9 h13
  simp only [Switch.start,List.cons_append,List.nil_append]
  iterate 7 lowerALU
  rw [cvt hi,cvt hk]
  have pos : Switch.words p.L = (Switch.words p.L - 1) + 1 := by
    unfold Switch.words
    rcases ok.shape with h|h <;> omega
  rw [pos]
  refine clearStep (i := 0) ok hc (by omega) ?_ (fun _ h => setupCert ok h cont)
  exact ⟨⟨h3,h8,h9,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem switch_inactive {p : Lane} {e : E} (shape : p.L = 4 ∨ p.L = 7)
    (hi : p.i < 2^31) (inactive : p.count ≤ p.i) (hc : e.code = code p.L)
    (h0 : e.initial 0 = some 32) (h1 : e.initial 1 = some (p.i/32))
    (h2 : e.initial 2 = some (p.i%32)) :
    Cert e (fun _ => False) e.start (code p.L) p.args := by
  rw [code,List.append_assoc,List.append_assoc,List.append_assoc,List.append_assoc,
      ← List.append_nil p.args]
  exact guardCert hi (Nat.lt_of_le_of_lt inactive hi) hc shape h0 h1 h2
    (fun _ h => False.elim (Nat.not_lt_of_le inactive h)) (fun _ => rfl)

#print axioms switch_entry
#print axioms switch_inactive
end ExpLUT
