import ExpLUT.DigitLane
import ExpLUT.DigitIndex

/-! The lane guard, constant divisions, zero loop, source address and
selected modulus load preceding the coefficient loop. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
namespace Digit
open Switch (Tower unroll Gives)

def Lane.Fixed (p : Lane) (s : S) :=
  s.regs 0 = some 32 ∧ s.regs 1 = some (p.i/32) ∧ s.regs 2 = some (p.i%32) ∧
  s.regs 3 = some depot ∧ s.regs 7 = some depot ∧ s.regs 8 = some depot ∧
  s.regs 9 = some (depot+bytes p.L) ∧ s.regs 16 = some p.ring

def Lane.Indexed (p : Lane) (s : S) :=
  p.Fixed s ∧ s.regs 15 = some p.src ∧ s.regs 27 = some (p.k/(3*p.L)*(6*p.L)) ∧
    s.regs 28 = some (p.d+3*p.L) ∧ s.regs 30 = some p.which

def Lane.Clearing (p : Lane) (i : Nat) (s : S) :=
  p.Indexed s ∧ s.regs 31 = some 0 ∧ s.regs 32 = some (depot+8*i) ∧ s.regs 33 = some i

def Lane.AtCoeff (p : Lane) (z : Nat) (s : S) :=
  p.Fixed s ∧ s.regs 44 = some p.countAt ∧ s.regs 46 = some (p.q p.limb) ∧
  s.regs 47 = some (p.countAt+1) ∧ s.regs 49 = some z ∧ s.regs 53 = some p.origin

private theorem mad {i : Nat} (small : i < 2^31) :
    AluOp.apply (.madLo 32) [i/32,32,i%32] = i := by
  change (i/32*32+i%32)%2^32 = _
  omega

private theorem guardCert {p : Lane} {s : S} {e : E} {tail tr}
    (hi : p.i < 2^31) (hn : p.count < 2^31) (exit : e.code[exitAt p.L]? = some (none,.exit))
    (shape : p.L = 4 ∨ p.L = 7)
    (h0 : s.regs 0 = some 32) (h1 : s.regs 1 = some (p.i/32)) (h2 : s.regs 2 = some (p.i%32))
    (cont : ∀ t : S, p.i < p.count →
      t.regs 0 = some 32 → t.regs 1 = some (p.i/32) → t.regs 2 = some (p.i%32) →
      t.regs 3 = some depot → t.regs 5 = some p.src → t.regs 6 = some p.ring →
      t.regs 7 = some depot → t.regs 8 = some depot → t.regs 9 = some (depot+bytes p.L) →
      t.regs 13 = some p.i → Cert e (fun _ => False) t tail tr)
    (early : p.count ≤ p.i → tr = []) :
    Cert e (fun _ => False) s (head p.L ++ tail) (p.args ++ tr) := by
  simp only [head,Lane.args,List.cons_append,List.nil_append]
  lowerALU
  iterate 3 (apply Cert.load rfl)
  iterate 7 lowerALU
  simp only [show ∀ x, AluOp.apply .mov [x] = x from fun _ => rfl]
  rw [mad hi]
  lowerALU
  rw [show AluOp.apply (.setp .ge 32 true) [p.i,p.count] = (if p.i < p.count then 0 else 1) by
    simp [AluOp.apply,Cmp.on,Cmp.test,toInt]; split_ifs <;> omega]
  split
  next h =>
    apply Cert.skip rfl
    refine cont _ h h0 h1 h2 rfl rfl rfl rfl rfl ?_ rfl
    rcases shape with h|h <;> rw [h] <;> rfl
  next h =>
    rw [early (by omega)]
    exact Cert.early rfl rfl exit

private theorem indexed {p : Lane} {s : S} {e : E} {tail tr}
    (ok : p.Ready)
    (h0 : s.regs 0 = some 32) (h1 : s.regs 1 = some (p.i/32)) (h2 : s.regs 2 = some (p.i%32))
    (h3 : s.regs 3 = some depot) (h5 : s.regs 5 = some p.src) (h6 : s.regs 6 = some p.ring)
    (h7 : s.regs 7 = some depot) (h8 : s.regs 8 = some depot) (h9 : s.regs 9 = some (depot+bytes p.L))
    (h13 : s.regs 13 = some p.i)
    (cont : ∀ t, p.Clearing 0 t → Cert e (fun _ => False) t tail tr) :
    Cert e (fun _ => False) s (index p.L ++ tail) tr := by
  obtain ⟨size,hk,_,_,_,hd,_⟩ := digit_sizes ok
  have hi := ok.active
  have dv := (digit_div (x := p.i) (by omega) ok.shape).1
  have dv' := (digit_div (x := p.k) (by rcases ok.shape with h|h <;> omega) ok.shape).2
  change divideValue _ _ _ = p.d at dv
  simp only [divideValue] at dv dv'
  simp only [index,divide,List.cons_append,List.nil_append]
  iterate 6 lowerALU
  rw [dv]
  iterate 2 lowerALU
  rw [show AluOp.apply (.sub 32) [p.i,AluOp.apply (.mulLo 32) [p.d,6*p.L]] = p.k by
    simp [AluOp.apply,ofInt,Lane.d,Lane.k]
    rcases ok.shape with h|h <;> rw [h] <;> omega]
  iterate 4 lowerALU
  rw [dv']
  iterate 4 lowerALU
  rw [show AluOp.apply (.sub 32) [p.k,AluOp.apply (.mulLo 32) [p.k/(3*p.L),3*p.L]] = p.which by
    simp [AluOp.apply,ofInt,Lane.which]
    rcases ok.shape with h|h <;> rw [h] <;> omega]
  iterate 3 lowerALU
  apply cont
  refine ⟨⟨⟨h0,h1,h2,h3,h7,h8,h9,rfl⟩,rfl,?_,?_,rfl⟩,rfl,rfl,rfl⟩
  · refine congrArg some (Nat.mod_eq_of_lt (a := p.k/(3*p.L)*(6*p.L)) (b := 2^32) ?_)
    rcases ok.shape with h|h <;> rw [h] <;> omega
  · refine congrArg some (Nat.mod_eq_of_lt (a := p.d+3*p.L) (b := 2^32) ?_)
    rcases ok.shape with h|h <;> omega

private theorem clearStep {p : Lane} {s : S} {e : E} {rest mark} {i n : Nat}
    (ok : p.Ready) (tgt : Targets p.L mark e.code) (left : i + n + 1 = words p.L)
    (state : p.Clearing i s)
    (cont : ∀ t, p.Indexed t → Cert e (fun _ => False) t (prep p.L ++ coeffTail p.L mark) rest) :
    Cert e (fun _ => False) s (clear p.L ++ (prep p.L ++ coeffTail p.L mark))
      (unroll Switch.clearAt i (n+1) ++ rest) := by
  induction n generalizing i s with
  | _ =>
    obtain ⟨basic,zero,addr,index⟩ := state
    have maxlen : words p.L ≤ 224 := by
      unfold words Switch.words
      rcases ok.shape with h|h <;> omega
    have bound : i < 224 := by
      unfold words Switch.words at left
      rcases ok.shape with h|h <;> omega
    rw [unroll]
    simp only [clear,Switch.clearAt,List.cons_append,List.nil_append]
    apply Cert.localPair 0 0
    · simp [TState.val,addr,ofInt,depot,Switch.depot]
      omega
    · exact zero
    · exact zero
    lowerALU
    rw [show AluOp.apply (.add 64) [depot+8*i,8] = depot+8*(i+1) by
      change (depot+8*i+8) % 2^64 = _
      unfold depot Switch.depot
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
        simpa [Lane.Indexed,Lane.Fixed,TState.adv,TState.set] using basic
    | apply Cert.take
      · simp [TState.adv,TState.set,AluOp.apply,Cmp.on,Cmp.test]
        omega
      · rw [tgt.clear]
        rename_i n ih
        refine ih (i := i+1) (by omega) ?_
        exact ⟨by simpa [Lane.Indexed,Lane.Fixed,TState.adv,TState.set] using basic,zero,rfl,rfl⟩


private theorem prepCert {p : Lane} {s : S} {e : E} {tail tr}
    (ok : p.Ready) (state : p.Indexed s)
    (cont : ∀ t, p.AtCoeff 0 t → Cert e (fun _ => False) t tail tr) :
    Cert e (fun _ => False) s (prep p.L ++ tail) (p.qRead :: tr) := by
  obtain ⟨fixed,src,a,b,x⟩ := state
  have ring := fixed.2.2.2.2.2.2.2
  obtain ⟨_,_,hw,hl,hc,_,hp⟩ := digit_sizes ok
  have sm : p.which < 21 := by rcases ok.shape with h|h <;> omega
  have div := digit_three sm
  change divThree p.which = p.limb at div
  simp only [divThree] at div
  have limit := ok.ring
  have bound := ok.src
  unfold Lane.origin bytes Switch.bytes B at bound
  unfold B at limit
  have psmall : p.polyAt < 84 := by rcases ok.shape with h|h <;> omega
  have lsmall : p.limb < 7 := by rcases ok.shape with h|h <;> omega
  simp only [prep,Lane.qRead,List.cons_append,List.nil_append]
  iterate 3 lowerALU
  rw [div]
  lowerALU
  rw [show AluOp.apply (.cvt 64 32 true) [p.limb] = p.limb by
    simp [AluOp.apply,ofInt,toInt]; split_ifs <;> omega]
  lowerALU
  rw [show AluOp.apply (.add 32) [p.d+3*p.L,p.k/(3*p.L)*(6*p.L)] = p.polyAt by
    change p.polyAt % 2^32 = _; omega]
  lowerALU
  rw [show AluOp.apply (.cvt 64 32 true) [p.polyAt] = p.polyAt by
    simp [AluOp.apply,ofInt,toInt]; split_ifs <;> omega]
  lowerALU
  rw [show AluOp.apply (.mulWide 32 true) [p.limb,8] = 8*p.limb by
    change ofInt 64 (toInt 32 p.limb * 8) = _
    unfold ofInt toInt; split <;> omega]
  iterate 3 lowerALU
  rw [show AluOp.apply (.sub 32) [p.which,AluOp.apply (.mulLo 32) [p.limb,3]] = p.countAt by
    simp [AluOp.apply,ofInt,Lane.countAt,Lane.limb]; omega]
  lowerALU
  rw [show AluOp.apply (.add 32) [p.countAt,1] = p.countAt+1 by
    change (p.countAt+1)%2^32 = _; omega]
  apply Cert.load
  · simp [TState.val,TState.adv,TState.set,AluOp.apply,ofInt]
    omega
  lowerALU
  rw [show AluOp.apply (.and 32) [p.countAt+1,3] = p.countAt+1 by
    change ((p.countAt+1) &&& (2^2-1))%2^32 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega]
  iterate 2 lowerALU
  split
  next shape =>
    iterate 4 lowerALU
    apply cont
    refine ⟨by simpa [Lane.Fixed,TState.adv,TState.set] using fixed,rfl,rfl,rfl,rfl,?_⟩
    simp [TState.adv,TState.set,Lane.origin,bytes,Switch.bytes,AluOp.apply,Nat.shiftLeft_eq,shape]
    rw [shape] at bound
    omega
  next ne =>
    have shape := ok.shape.resolve_left ne
    iterate 4 lowerALU
    apply cont
    refine ⟨by simpa [Lane.Fixed,TState.adv,TState.set] using fixed,rfl,rfl,rfl,rfl,?_⟩
    simp [TState.adv,TState.set,Lane.origin,bytes,Switch.bytes,AluOp.apply,Nat.shiftLeft_eq,shape]
    rw [shape] at bound
    omega

end Digit
open Digit

theorem digit_entry {p : Lane} {e : E} {mark tr} (ok : p.Ready)
    (hc : e.code = program p.L mark)
    (h0 : e.initial 0 = some 32) (h1 : e.initial 1 = some (p.i/32)) (h2 : e.initial 2 = some (p.i%32))
    (cont : ∀ s, p.AtCoeff 0 s → Cert e (fun _ => False) s (coeffTail p.L mark) tr) :
    Cert e (fun _ => False) e.start (program p.L mark)
      (p.args ++ (Switch.unroll Switch.clearAt 0 (Digit.words p.L) ++ (p.qRead :: tr))) := by
  have tgt : Targets p.L mark e.code := by rw [hc]; exact digit_targets ok.shape _
  have small := (digit_sizes ok).1
  have hi := ok.active
  have eq : program p.L mark = Digit.head p.L ++ (Digit.index p.L ++ (Digit.clear p.L ++ (prep p.L ++ coeffTail p.L mark))) := by
    simp only [program,coeffTail,Digit.rest,List.append_assoc]
  rw [eq]
  apply guardCert (by omega) (by omega) tgt.exit ok.shape h0 h1 h2 _ (by intro; omega)
  intro s _ a b c d f g u v w x
  refine indexed ok a b c d f g u v w x ?_
  intro t st
  have pos : Digit.words p.L = Digit.words p.L-1+1 := by
    unfold Digit.words Switch.words
    rcases ok.shape with h|h <;> omega
  rw [pos]
  exact clearStep ok tgt (by omega) st (fun _ state => prepCert ok state cont)

theorem digit_inactive {p : Lane} {e : E} {mark}
    (shape : p.L = 4 ∨ p.L = 7) (hi : p.i < 2^31) (inactive : p.count ≤ p.i)
    (hc : e.code = program p.L mark)
    (h0 : e.initial 0 = some 32) (h1 : e.initial 1 = some (p.i/32)) (h2 : e.initial 2 = some (p.i%32)) :
    Cert e (fun _ => False) e.start (program p.L mark) p.args := by
  simp only [program,List.append_assoc]
  rw [← List.append_nil p.args]
  exact guardCert hi (Nat.lt_of_le_of_lt inactive hi)
    (by rw [hc]; exact (digit_targets shape mark).exit) shape h0 h1 h2
    (fun _ h => False.elim (Nat.not_lt_of_le inactive h)) (fun _ => rfl)

#print axioms digit_entry
#print axioms digit_inactive
end ExpLUT
