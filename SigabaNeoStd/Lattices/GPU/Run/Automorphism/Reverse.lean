import SigabaNeoStd.Lattices.GPU.Run.Automorphism.Loop

namespace SigabaNeo.Lattices.GPU.Automorphism
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-! Loop entry and exit, including the degree-one bypass. -/

variable {p : Param} {P : Machine (GridId p)} {t : GridId p} {L : Layout}
    {k x : ByteArray} {s : Thread} {i j : ℕ} {M N : Mem}

variable {scalar : UInt64}

theorem twice {q : ℕ} (h : q < 2^60) : shl64 (u q) 1 = u (2*q) := by
  rw [show (1:UInt64) = u 1 by rfl,shl_ofNat (by decide) (by omega),Nat.mul_comm]
  rfl

theorem odd_eq (p : Param) (i : ℕ) :
    shl64 (u (reverse p.depth (p.slot i) 0)) 1 ||| 1 = p.odd i := by
  rw [twice (lt_trans (reverse_lt _ _) p.degree_lt)]
  exact or_low (e := 1) (b := 1) (by decide)

theorem skip_eq (p : Param) :
    (if (u p.degree).toNat < (2:UInt64).toNat then (1:UInt64) else 0) = skip p.depth := by
  rw [toNat_ofNat_lt (by have := p.degree_lt;omega)]
  rfl

theorem taken_skip {d : ℕ} (hd : d = 0) : skip d = 1 := by subst d;rfl

theorem enter_skip {d j : ℕ} (hd : d = j+1) : skip d = 0 := by
  subst d
  exact ite_eq_right (not_lt_of_ge (by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (by positivity)))

theorem firstReverse (D : Device p P L k x) (h : Abs s 31 (first p L scalar i)) :
    ∃ z, Lane P t (ro 1) M N s z blank ∧ Abs z 46 (mid p L scalar i) := by
  obtain ⟨w,f,hw⟩ := straight (R := ro 1) (M := M) (N := N) h (D.codeEq t) (D.window t)
    2 [] ((30,skip p.depth)::(31,1)::first p L scalar i)
    rfl ⟨congrArg some (skip_eq p),by live⟩
  cases hdepth : p.depth with
  | zero =>
    obtain ⟨z,g,hz⟩ := taken (R := ro 1) (M := M) (N := N) hw (D.codeEq t)
      (p := 30) (dest := 46) (v := 1) rfl (congrArg some (taken_skip hdepth)) (by decide)
    have odd : p.odd i = 1 := by rw [Param.odd,hdepth];rfl
    refine ⟨z,f.before g,hz.sub (Live.sub ?_)⟩
    rw [mid,odd];live
  | succ d =>
    have n : 2^(d+1) = p.degree := by rw [Param.degree,hdepth]
    obtain ⟨a,g,ha⟩ := straight (R := ro 1) (M := M) (N := N) hw (D.codeEq t)
      (D.window t) 4 [] (withinLoop false p L scalar i (d+1) (p.slot i) 0)
      rfl ⟨congrArg some (enter_skip hdepth),rfl,rfl,congrArg some (congrArg u n.symm),by live⟩
    have hdeg := p.degree_lt
    obtain ⟨b,l,hb⟩ := loop (M := M) (N := N) (t := t) (scalar := scalar) (i := i) (b := false)
      (a := 0) (d := d) (q := p.slot i) D ha
      (by have : p.slot i < p.degree := Nat.mod_lt _ p.degree_pos;omega) (by rw [n];omega)
    have value : shl64 (u (reverse (d+1) (digit false (p.slot i)) 0)) 1 ||| 1 = p.odd i := by
      rw [← hdepth];exact odd_eq _ _
    obtain ⟨z,e,hz⟩ := straight (R := ro 1) (M := M) (N := N) hb
      (D.codeEq t) (D.window t) 2 [] (mid p L scalar i) rfl ⟨congrArg some value,by live⟩
    exact ⟨z,f.before (g.before (l.before e)),hz⟩

theorem secondReverse (D : Device p P L k x) (h : Abs s 58 (second p L scalar i)) :
    ∃ z, Lane P t (ro 1) M N s z blank ∧ Abs z 68 (outputRegs p L scalar i) := by
  cases hdepth : p.depth with
  | zero =>
    obtain ⟨a,f,ha⟩ := straight (R := ro 1) (M := M) (N := N) h (D.codeEq t)
      (D.window t) 1 [] ((30,skip p.depth)::(48,0)::atEnd L i (p.slot i)) rfl (by live)
    obtain ⟨z,g,hz⟩ := taken (R := ro 1) (M := M) (N := N) ha (D.codeEq t)
      (p := 30) (dest := 68) (v := 1) rfl (congrArg some (taken_skip hdepth)) (by decide)
    refine ⟨z,f.before g,hz.sub (Live.sub ?_)⟩
    rw [outputRegs,Param.sourceSlot,hdepth];live
  | succ d =>
    have n : 2^(d+1) = p.degree := by rw [Param.degree,hdepth]
    let q := p.exponent scalar i
    obtain ⟨a,f,ha⟩ := straight (R := ro 1) (M := M) (N := N) h (D.codeEq t)
      (D.window t) 3 [] (withinLoop true p L scalar i (d+1) q.toNat 0)
      rfl ⟨congrArg some (enter_skip hdepth),rfl,congrArg some (show u q.toNat = q from UInt64.ofNat_toNat).symm,
        congrArg some (congrArg u n.symm),by live⟩
    obtain ⟨z,g,hz⟩ := loop (M := M) (N := N) (t := t) (scalar := scalar) (i := i) (b := true)
      (a := 0) (d := d) (q := q.toNat) D ha q.toNat_lt
      (by rw [n];have := p.degree_lt;omega)
    refine ⟨z,f.before g,?_⟩
    rw [outputRegs,Param.sourceSlot,hdepth]
    exact hz

end SigabaNeo.Lattices.GPU.Automorphism
