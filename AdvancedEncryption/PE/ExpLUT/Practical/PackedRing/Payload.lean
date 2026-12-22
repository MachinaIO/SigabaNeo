import PE.ExpLUT.Practical.PackedRing.Companion
import PE.ExpLUT.Practical.CompactCorrectness

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
variable {big : Bool} {x : Buffer} {A : Model false}

theorem mono_eval (hm : m ∈ towers big) (hd : d < N) (a : ZMod (modulus big)) (i : ℕ) :
    nttAt (psi m:ZMod m) (cast big hm ∘ Compact.mono (n := N) d a) i =
      cast big hm a*((psi m:ZMod m)^slotExponent i N)^d := by
  have hd' : d < 2*N := by omega
  have he (j : Fin N) : j.val = d ↔ j = ⟨d,hd⟩ := by rw [Fin.ext_iff]
  simp only [nttAt,Function.comp_apply,Compact.mono,Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt hd',
    ite_eq_left hd,he,apply_ite (cast big hm),map_zero,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

theorem weight_cast (hm : m ∈ towers false) (hd : d < 30) :
    Rep m (weight d m) (cast false hm ↑(crtWeight calendar d)) := by
  have h := weight_rep hd m (valid hm)
  rw [scalar,← map_intCast (ZMod.castHom (q_dvd hm) (ZMod m)),ZMod.coe_valMinAbs] at h
  exact h

def weightSlots (d : ℕ) : Buffer := fun m _ => weight d m
theorem weight_spectrum (hd : d < 30) :
    Spectrum false (weightSlots d) (Compact.mono 0 ↑(crtWeight calendar d)) := by
  intro m hm i
  rw [mono_eval hm (by decide),pow_zero,mul_one]
  exact weight_cast hm hd

def halfWords : Buffer := fun m i => if i=0 then (m+1)/2 else 0
theorem half_message :
    Enc false halfWords (Compact.mono 0 (Compact.payload calendar.q true)) := by
  intro m hm i
  simp only [Function.comp_apply,Compact.mono,halfWords,Nat.zero_mod,N,
    show 0 < 32768 by decide]
  split
  · exact message_half hm
  · rw [map_zero];exact ⟨pos (valid hm),Nat.cast_zero⟩

def moveWord (m a i d : ℕ) := if d=0 then a else
  mul64 m a (twiddle m (((2*reverseBits i N+1)*d)%(2*N)))

theorem move_rep {y : ZMod m} (h : Rep m a y) (hm : Valid m) (i d : ℕ) :
    Rep m (moveWord m a i d) (y*((psi m:ZMod m)^slotExponent i N)^d) := by
  rw [moveWord]
  split
  · rename_i he;rw [he,pow_zero,mul_one];exact h
  rw [← pow_mul,pow_eq_pow_mod _ (period hm)]
  exact h.wide (twiddle_rep hm _) hm

def moveSlots (x : Buffer) (d : ℕ) : Buffer := fun m i => moveWord m (x m i) i d
theorem Spectrum.move (hx : Spectrum false x A) (hd : d < N) :
    Spectrum false (moveSlots x d) (negacyclicMul (Compact.mono d 1) A) := by
  intro m hm i
  rw [map_negacyclicMul,ntt_mul (valid hm),mono_eval hm hd,map_one,one_mul,mul_comm]
  exact move_rep (hx m hm i) (valid hm) _ _

def payloadWord (s : Buffer) (e j m i : ℕ) :=
  let g := weight (j%30) m
  let a := if j < 30 then s m (source i (autoIndex e)) else 1
  if g=0 then 0 else mul64 m a g

def payloadSlots (s : Buffer) (e j : ℕ) : Buffer := fun m i => payloadWord s e j m i

theorem payload_rep {a : ℕ} {y : ZMod m} (hm : Valid m) (ha : Rep m a y)
    (hw : Rep m b (k:ZMod m)) :
    Rep m (if b=0 then 0 else mul64 m a b) (y*k) := by
  split
  · rename_i hb;rw [← hw.eq,hb,Nat.cast_zero,mul_zero];exact ⟨pos hm,Nat.cast_zero⟩
  · exact ha.wide hw hm

def basisGad (r j : ℕ) : Model false := Compact.gad calendar r j

def payloadRef (s : Model false) (e j : ℕ) : Model false :=
  negacyclicMul (autCoeffs N (Compact.group calendar e) s) (basisGad 0 j) +
    basisGad 1 j

theorem Spectrum.payload (hx : Spectrum false x A) (e : ℕ) (hj : j < 60) :
    Spectrum false (payloadSlots x e j) (payloadRef A e j) := by
  have hauto := hx.aut (auto_index e).2.1
  rw [(auto_index e).1] at hauto
  rw [payloadRef]
  by_cases hl : j < 30
  · have ha : basisGad 0 j = Compact.mono 0 ↑(crtWeight calendar (j%30)) := by
      rw [basisGad,Compact.gad,ite_eq_left (show 0=j/calendar.tau by change 0=j/30;omega)];rfl
    have hb : basisGad 1 j = 0 := by
      rw [basisGad,Compact.gad,ite_eq_right (show ¬1=j/calendar.tau by change ¬1=j/30;omega)];rfl
    rw [ha,hb,add_zero]
    intro m hm i
    rw [map_negacyclicMul,ntt_mul (valid hm),mono_eval hm (by decide),pow_zero,mul_one]
    have hh := weight_cast hm (d := j%30) (by omega)
    rw [map_natCast] at hh
    rw [map_natCast,payloadSlots,payloadWord,ite_eq_left hl,(auto_index e).1]
    exact payload_rep (valid hm) (hauto _ hm i) hh
  · have ha : basisGad 1 j = Compact.mono 0 ↑(crtWeight calendar (j%30)) := by
      rw [basisGad,Compact.gad,ite_eq_left (show 1=j/calendar.tau by change 1=j/30;omega)];rfl
    have hb : basisGad 0 j = 0 := by
      rw [basisGad,Compact.gad,ite_eq_right (show ¬0=j/calendar.tau by change ¬0=j/30;omega)];rfl
    rw [ha,hb,negacyclicMul_zero,zero_add]
    intro m hm i
    rw [mono_eval hm (by decide),pow_zero,mul_one]
    have hh := weight_cast hm (d := j%30) (by omega)
    rw [map_natCast] at hh
    rw [map_natCast,payloadSlots,payloadWord,ite_eq_right hl]
    simpa only [one_mul] using payload_rep (valid hm)
      (show Rep m 1 1 from ⟨(prime (valid hm)).one_lt,Nat.cast_one⟩) hh

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
