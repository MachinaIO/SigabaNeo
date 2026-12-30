import SigabaNeoStd.Lattices.GPU.Run.Residue.Store

namespace SigabaNeo.Lattices.GPU.Residue
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem step (i : ℕ) (hi : i < 128) :
    (AluOp.add 32).apply [(UInt64.ofNat i).toNat,1] = (UInt64.ofNat (i+1)).toNat := by
  simp only [AluOp.apply, UInt64.toNat_ofNat']
  omega

private theorem more (i : ℕ) (hi : i < 128) :
    (AluOp.setp .lt 32 false).apply [(UInt64.ofNat (i+1)).toNat,128] =
      (if i+1 < 128 then (1:UInt64) else 0).toNat := by
  simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,↓reduceIte,
    decide_eq_true_eq, Int.ofNat_lt,UInt64.toNat_ofNat']
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem valid (x : ℕ) (hx : x < 2^33) :
    (if (UInt64.ofNat x).toNat < (UInt64.ofNat 5234636801).toNat then (1:UInt64) else 0) =
      if x < modulus then 1 else 0 := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : x < 2^64)]
  rfl

variable {T : Type} [Subsingleton T] [Inhabited T] {P : Prog T Nat Nat Loc Reg}
  {WL : Loc → Prop} {o c a out : UInt64}

private theorem loop (r : ByteArray) (size : r.size = 1024)
    (hc : (P.env default).code = code)
    (d : Destination P WL o out)
    (load : ∀ j < r.size, RdB P WL (c + UInt64.ofNat j) (byteWord (byteAt r j)))
    (i t : ℕ) (hn : i+t+1 = 128) (s : TState Reg) (h : Abs s 7 (regs o c a i)) :
    Finished P WL s a (scan r i (t+1)) := by
  induction t using Nat.strong_induction_on generalizing i s with
  | ind t ih =>
    have hi : i < 128 := by omega
    let x := draw33 r i
    have hx : x < 2^33 := Nat.mod_lt _ (by decide)
    obtain ⟨_,r₁,h₁⟩ := read r size hi hc load h
    obtain ⟨_,r₂,h₂⟩ := h₁.block (WL := WL) hc 1 []
      ((21,if x < modulus then 1 else 0)::(20,UInt64.ofNat x)::regs o c a i)
      rfl ⟨congrArg some (valid x hx),by live⟩
    obtain ⟨_,r₃,h₃⟩ := h₂.op (WL := WL) hc rfl rfl rfl rfl _ (step i hi)
    have pre := r₁.andThen (r₂.andThen r₃)
    rw [scan]
    by_cases ok : x < modulus
    · rw [ite_eq_left ok]
      rw [ite_eq_left ok] at h₃
      obtain ⟨_,r₄,h₄⟩ := h₃.taken hc rfl rfl (by decide)
      exact (success hc d (h₄.sub (Live.sub (by live)))).before (pre.andThen r₄)
    · rw [ite_eq_right ok]
      rw [ite_eq_right ok] at h₃
      obtain ⟨_,r₄,h₄⟩ := h₃.fall hc rfl rfl
      obtain ⟨_,r₅,h₅⟩ := h₄.op (WL := WL) hc rfl rfl rfl rfl _ (more i hi)
      have p := pre.andThen (r₄.andThen r₅)
      cases t with
      | zero =>
        rw [ite_eq_right (by omega : ¬ i+1 < 128)] at h₅
        obtain ⟨_,r₆,h₆⟩ := h₅.fall hc rfl rfl
        exact (exhausted hc d (h₆.sub (Live.sub (by live)))).before (p.andThen r₆)
      | succ t =>
        rw [ite_eq_left (by omega : i+1 < 128)] at h₅
        obtain ⟨z,r₆,h₆⟩ := h₅.taken hc rfl rfl (by decide)
        have ht := ih t (by omega) (i+1) (by omega) z (h₆.sub (Live.sub (by live)))
        exact ht.before (p.andThen r₆)

private theorem getWord (v : UInt64) (o : ℕ)
    (ho : o < (ofWords 1 (fun _ => v)).data.size) :
    (ofWords 1 (fun _ => v)).data[o] = splitByte v o := by
  have hi : o < 8 := by
    change o < (ofWords 1 (fun _ => v)).size at ho
    rw [ofWords_size] at ho
    exact ho
  rw [ofWords_get, Nat.mod_eq_of_lt hi]
  rfl

private theorem runResult (r : ByteArray) (size : r.size = 1024)
    (y : Bool × UInt64) (eq : scan r 0 128 = y) :
    ptxSemantics.Terminates uniformResidue_prog (some singleThreadPtxConfig) [] 0 1
      Fin.elim0 Fin.elim0 r (fun _ => 8) (fun _ => 8) 0 [] (status y.1)
      (fun _ => ofWords 1 (fun _ => y.2)) := by
  rw [show (Fin.elim0 : Fin 0 → ℕ) = (fun _ => 8) from funext fun i => i.elim0]
  refine terminates_of_bytes kernelOk (N := 1) (size := 8) (by decide) [] Fin.elim0
    Fin.elim0 (fun i => i.elim0) r _ true (splitByte y.2) _ (ofWords_size _ _)
    (getWord _) ?_
  intro T _ _ Q W pA iD oD inA outA cA sA X B s h
  have d : Destination Q W oD outA :=
    ⟨X.outD, by simpa using B.put 0 4 (by decide) (by decide) (by decide) (by decide),
      by rw [off_eq]; exact B.put 4 4 (by decide) (by decide) (by decide) (by decide)⟩
  obtain ⟨s₁,r₁,h₁⟩ := h.block X.code 7 [oD,cA,sA] (regs oD cA sA 0) rfl
    ⟨X.p2,X.p4,X.p5,by live⟩
  have run : Finished Q W s₁ sA (scan r 0 128) := loop r size X.code d X.coinB 0 127 (by decide) _ h₁
  rw [eq] at run
  obtain ⟨z,rz,hz⟩ := run
  have hs : status y.1 = 0 ∨ status y.1 = 1 := by
    unfold status
    split <;> simp
  exact ⟨z,46,_,rz.before r₁,hz,.inr ⟨rfl,hs,_,_,rfl,rfl,rfl,rfl⟩⟩

theorem terminates (r : ByteArray) (size : r.size = 1024) :
    ptxSemantics.Terminates uniformResidue_prog (some singleThreadPtxConfig) [] 0 1
      Fin.elim0 Fin.elim0 r (fun _ => 8) (fun _ => 8) 0 [] (status (scan r 0 128).1)
      (fun _ => ofWords 1 (fun _ => (scan r 0 128).2)) :=
  runResult r size _ rfl

end SigabaNeo.Lattices.GPU.Residue
