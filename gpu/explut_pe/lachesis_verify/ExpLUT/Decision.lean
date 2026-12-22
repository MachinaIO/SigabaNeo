import ExpLUT.Formula
import ExpLUT.Radix
import ExpLUT.Production

namespace ExpLUT
open Lachesis Formula
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def towers (p : PhaseInput) (L : Nat) := (List.range L).map p.modulus

/-- Numeric interpretation of the ring table and the constant coefficient.
    The inverse and its high product factor occupy consecutive words. -/
structure DecodeData (p : PhaseInput) (L : Nat) (table : Int → Nat)
    (inv : Nat → Nat → Nat) (v : Nat → Nat) : Prop where
  valid : RadixTable (towers p L) inv
  residue : ∀ i < L, p.phase (16*i) 4 = v (p.modulus i)
  modulus : ∀ i < L, table (8*i : Nat) = p.modulus i
  factors : ∀ i j, i < j → j < L →
    table (inverseOffset L i j) = inv (p.modulus i) (p.modulus j) ∧
    table (inverseOffset L i j + 8) = inv (p.modulus i) (p.modulus j) * B / p.modulus j

variable {p : PhaseInput} {L : Nat} {table : Int → Nat} {inv : Nat → Nat → Nat}
  {v : Nat → Nat}

def crtByte (h : DecodeData p L table inv v) :=
  (decide (((towers p L).prod : Int) ≤
    4 * |(radixCRT h.valid v : ZMod (towers p L).prod).valMinAbs|)).toNat

private def bits (b : Bool) : Nat := if b then 2^32-1 else 0

private theorem gt_lt (r d : Nat) :
    AluOp.apply (.setp .gt 64 false) [r,shr d 1] = lt (shr d 1) r := by
  simp [lt,AluOp.apply,Cmp.on,Cmp.test]

private theorem evalMask (w : TailCmd.Words) (x d : Formula)
    (hd : d.eval table w < B) (hx : x.eval table w < B) :
    (mask x d).eval table w = bits (decide (d.eval table w / 2 < x.eval table w)) := by
  change sel _ _ (AluOp.apply (.setp .gt 64 false) [x.eval table w,shr (d.eval table w) 1]) = _
  have hs : shr (d.eval table w) 1 = d.eval table w / 2 := by
    change (d.eval table w % B) >>> 1 = _
    rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt hd]
  rw [gt_lt,select,hs,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt (show d.eval table w / 2 < B by omega)]
  simp [bits,eval]

private theorem zeroTest {x : Nat} (hx : x < B) (a b : Nat) :
    sel a b (AluOp.apply (.setp .eq 64 true) [x,0]) = if x = 0 then a else b := by
  simp [sel,AluOp.apply,Cmp.on,Cmp.test,toInt,B] at *
  split_ifs <;> omega

private theorem evalDrop (w : TailCmd.Words) (i j : Nat) (x r : Formula) :
    (dropTower L i j x r).eval table w =
      shoup (dcInput (x.eval table w) (r.eval table w) (table (8*i : Nat)) (table (8*j : Nat)))
        (table (inverseOffset L i j)) (table (inverseOffset L i j+8)) (table (8*j : Nat)) := by
  unfold dcInput
  rw [← gt_lt]
  rfl

private theorem evalSigns (h : DecodeData p L table inv v) (is : List Nat)
    (hs : is.Pairwise (· < ·)) (hl : ∀ i ∈ is, i < L)
    (ht : RadixTable (is.map p.modulus) inv)
    (x : Nat → Nat) (hx : ∀ q ∈ is.map p.modulus, x q < q)
    (f : Formula.File) (hf : ∀ i ∈ is, (f i).eval table p.constantWords = x (p.modulus i))
    (prev : Option Formula) (neg : Bool)
    (hp : match prev with
      | none => neg = false
      | some a => a.eval table p.constantWords = bits neg) :
    (signs L is f prev).eval table p.constantWords =
      bits (radixSign inv (is.map p.modulus) x neg) := by
  induction is generalizing f x prev neg with
  | nil =>
    cases prev <;> simp [signs,radixSign] at hp ⊢
    · rw [hp]; rfl
    exact hp
  | cons i is ih =>
    rw [List.map_cons] at ht hx ⊢
    rw [signs.eq_def,radixSign]
    have hi := hl i (.head _)
    have qi : (modulus i).eval table p.constantWords = p.modulus i := h.modulus i hi
    have fi := hf i (.head _)
    have di := (ht.moduli _ (.head _)).2
    have xi := hx _ (.head _)
    have hd : (modulus i).eval table p.constantWords < B := by rw [qi]; omega
    have hr : (f i).eval table p.constantWords < B := by rw [fi]; omega
    refine ih hs.of_cons (fun j hj => hl j (.tail _ hj))
      ⟨fun q hq => ht.moduli q (.tail _ hq),ht.inverses.of_cons⟩
      _ (radixDrop_lt ht hx) _ ?_ _ _ ?_
    · intro j hj
      have hj' := hl j (.tail _ hj)
      obtain ⟨hw,ht'⟩ := h.factors i j ((List.pairwise_cons.mp hs).1 j hj) hj'
      rw [evalDrop,hw,ht',h.modulus _ hi,h.modulus _ hj',fi,hf _ (.tail _ hj)]
      rfl
    · have hm := evalMask p.constantWords (f i) (modulus i) hd hr
      rw [fi,qi] at hm
      cases prev with
      | none =>
        change neg = false at hp
        rw [hp]
        change (mask _ _).eval _ _ = _
        rw [hm]
        split
        · rename_i he
          simp [he]
        rfl
      | some a =>
        change a.eval table p.constantWords = bits neg at hp
        change sel (a.eval table p.constantWords) ((mask (f i) (modulus i)).eval table p.constantWords)
          (AluOp.apply (.setp .eq 64 true) [(f i).eval table p.constantWords,0]) = _
        rw [zeroTest hr,hm,hp,fi]
        split <;> rfl

private theorem evalDouble {q x : Nat} (hq : 2*q < B) (hx : x < q) :
    red (shl x 1) q = 2*x%q := by
  have he : shl x 1 = 2*x := by
    change (x <<< 1) % B = _
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [he,reduce hq (by omega)]

private theorem finalXor (a b : Bool) :
    let pred := fun x => AluOp.apply (.setp .eq 32 false) [AluOp.apply (.and 32) [bits x,1],1]
    TailCmd.bitValue (AluOp.apply (.xor 1) [pred a,pred b]) = if a = b then 0 else 1 := by
  cases a <;> cases b <;> decide

theorem decode_byte {t : DecodeTail} (matchPTX : matchesDecision L t = true)
    (h : DecodeData p L table inv v) (hc : p.Canonical (16*L)) :
    TailCmd.bitValue ((t.commands.foldl (TailCmd.update table) p.constantWords) t.bit) =
      crtByte h := by
  obtain ⟨ok,eq⟩ := matchesDecision_sound matchPTX
  rw [eval_result _ _ _ ok,eq]
  have can : ∀ q ∈ towers p L, v q < q := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    have hi' := List.mem_range.mp hi
    have hy := (hc (16*i) (by omega)).1
    have he : p.q (16*i) = p.modulus i := by unfold PhaseInput.q; congr 1; omega
    rw [he] at hy
    rw [← h.residue _ hi',PhaseInput.phase,he]
    exact Nat.mod_lt _ (by omega)
  have hf : ∀ i ∈ List.range L, (coefficient i).eval table p.constantWords = v (p.modulus i) := by
    intro i hi
    change p.phase (16*((24+113*i)/113)) 4 = _
    rw [show (24+113*i)/113 = i by omega,h.residue _ (List.mem_range.mp hi)]
  have hd : ∀ i ∈ List.range L, (double i).eval table p.constantWords = 2*v (p.modulus i)%p.modulus i := by
    intro i hi
    change red (shl ((coefficient i).eval table p.constantWords) 1) (table (8*i : Nat)) = _
    rw [hf i hi,h.modulus i (List.mem_range.mp hi)]
    have hm : p.modulus i ∈ towers p L := List.mem_map_of_mem hi
    exact evalDouble (h.valid.moduli _ hm).2 (can _ hm)
  have e1 := evalSigns h _ List.pairwise_lt_range (fun _ => List.mem_range.mp) h.valid v can
    coefficient hf none false rfl
  have e2 := evalSigns h _ List.pairwise_lt_range (fun _ => List.mem_range.mp) h.valid
    (fun q => 2*v q%q) (fun q hq => Nat.mod_lt _ (h.valid.moduli _ hq).1.pos)
    double hd none false rfl
  let pred := fun x => AluOp.apply (.setp .eq 32 false) [AluOp.apply (.and 32) [x,1],1]
  change TailCmd.bitValue (AluOp.apply (.xor 1)
    [pred ((signs L (List.range L) coefficient none).eval table p.constantWords),
     pred ((signs L (List.range L) double none).eval table p.constantWords)]) = _
  rw [e1,e2]
  exact (finalXor _ _).trans (radix_decodeZMod h.valid can)

#print axioms decode_byte

/-- The last global store is the canonical CRT threshold for the small profile. -/
theorem decode_small_crt (e : E) (t : DecodeTail)
    (h : DecodeData p 4 table inv v) (hc : p.Canonical 64) (nz : ∀ k, table k % B ≠ 0)
    (h0 : e.initial 0 = some 32) (h1 : e.initial 1 = some 0) (h2 : e.initial 2 = some 0)
    (hb : e.code = phaseHead 4 1289 36864 74752 ++ t.body 793 795 5120) (he : e.entry = 0)
    (hv : t.checked 793 795 (tailMarks 4) = true) (hm : matchesDecision 4 t = true)
    (ok : ∀ a ∈ phaseTrace p 4 36864 74752 ++ t.trace p.ring p.res 5120 table p.constantWords,
       Access.backed e a) :
    Progress e e.start (phaseTrace p 4 36864 74752 ++
      (t.commands.flatMap (TailCmd.access p.ring table) ++ [.write8 (address p.res 5120) (crtByte h)])) := by
  have run := decode_small e t p table hc nz h0 h1 h2 hb he hv ok
  rw [DecodeTail.trace, decode_byte hm h hc] at run
  exact run

#print axioms decode_small_crt

/-- The last global store is the canonical CRT threshold for the noisy profile. -/
theorem decode_noisy_crt (e : E) (t : DecodeTail)
    (h : DecodeData p 7 table inv v) (hc : p.Canonical 112) (nz : ∀ k, table k % B ≠ 0)
    (h0 : e.initial 0 = some 32) (h1 : e.initial 1 = some 0) (h2 : e.initial 2 = some 0)
    (hb : e.code = phaseHead 7 2652 263424 528640 ++ t.body 1373 8 8960) (he : e.entry = 0)
    (hv : t.checked 1373 8 (tailMarks 7) = true) (hm : matchesDecision 7 t = true)
    (ok : ∀ a ∈ phaseTrace p 7 263424 528640 ++ t.trace p.ring p.res 8960 table p.constantWords,
       Access.backed e a) :
    Progress e e.start (phaseTrace p 7 263424 528640 ++
      (t.commands.flatMap (TailCmd.access p.ring table) ++ [.write8 (address p.res 8960) (crtByte h)])) := by
  have run := decode_noisy e t p table hc nz h0 h1 h2 hb he hv ok
  rw [DecodeTail.trace, decode_byte hm h hc] at run
  exact run

#print axioms decode_noisy_crt
/-- Round half the modulus upwards, then round the centered magnitude
    divided by that half to the nearest integer, breaking ties upwards.
    The outer reduction gives the parity of the signed rounded result. -/
def nearestHalfByte (q a : Nat) : Nat :=
  let half := (q+1)/2
  ((2*a+half)/(2*half))%2

private theorem nearestHalf_eq {q a : Nat} (pos : 0 < q) (bound : 2*a ≤ q) :
    (decide ((q : Int) ≤ 4*(a : Int))).toNat = nearestHalfByte q a := by
  unfold nearestHalfByte
  dsimp only
  by_cases h : (q : Int) ≤ 4*(a : Int)
  · rw [decide_eq_true h, show (2*a+(q+1)/2)/(2*((q+1)/2)) = 1 from
      Nat.div_eq_of_lt_le (by omega) (by omega)]
    rfl
  rw [decide_eq_false h,Nat.div_eq_of_lt (by omega)]
  rfl

theorem crtByte_nearest (h : DecodeData p L table inv v) :
    crtByte h = nearestHalfByte (towers p L).prod
      (radixCRT h.valid v : ZMod (towers p L).prod).valMinAbs.natAbs := by
  have pos : 0 < (towers p L).prod :=
    List.prod_pos (fun d hd => (h.valid.moduli d hd).1.pos)
  let _ : NeZero (towers p L).prod := ⟨pos.ne'⟩
  rw [crtByte, Int.abs_eq_natAbs]
  apply nearestHalf_eq pos
  rw [ZMod.valMinAbs_natAbs_eq_min]
  omega

#print axioms crtByte_nearest
end ExpLUT
