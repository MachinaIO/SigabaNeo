import ExpLUT.InitAccess

/-! Increasing 64-bit stores with arbitrary source registers. A port may
belong to a single dense field or a field in a strided array of structures.
The result is pointwise on every address, including exterior bytes. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

structure Port where
  ptr : Nat
  off : Nat
  src : Nat → Nat
  count : Nat

def Port.save (p : Port) (j : Nat) : Guard Reg × Instr Reg :=
  (none,.st .weak (.sp .global) 8 (.disp p.ptr 64 (↑(p.off+8*j))) [.reg (p.src j)])

def Port.stores (p : Port) (j : Nat) : Nat → Code
  | 0 => []
  | k+1 => p.save j :: p.stores (j+1) k

def paint (dst : Nat) (v : Nat → Nat) (j k : Nat) (u : ByteMemory) : ByteMemory := fun x =>
  if dst+8*j ≤ x ∧ x < dst+8*(j+k) then
    some (byteOf (v ((x-dst)/8)) ((x-dst)%8)) else u x

theorem paint_step (dst : Nat) (v : Nat → Nat) (j k : Nat) (u : ByteMemory) :
    paint dst v (j+1) k (storeAt u (dst+8*j) 8 (v j)) = paint dst v j (k+1) u := by
  funext x
  by_cases own : dst+8*j ≤ x ∧ x < dst+8*j+8
  · rw [paint,ite_eq_right (by omega),storeAt,ite_eq_left own,paint,ite_eq_left (by omega),
        show (x-dst)/8 = j by omega,show (x-dst)%8 = x-(dst+8*j) by omega]
  simp only [paint,storeAt,ite_eq_right own]
  split_ifs <;> first | rfl | omega

structure Slot (l : Lane) (dst count : Nat) : Prop where
  room : CoveredBytes l.h dst (8*count)
  align : dst%8 = 0
  fit : dst+8*count ≤ B
  own : ∀ y, dst ≤ y → y < dst+8*count → Dense.ownsByte l.out l.a.n l.i y = true

variable {l : Lane} {m : Bytes} {f : Replay.Frame} {p : Port} {base j k dst count : Nat}
  {v : Nat → Nat} {tail : Code}

theorem Slot.word (slot : Slot l dst count) (hj : j < count) :
    CoveredBytes l.h (dst+8*j) 8 ∧ (dst+8*j)%8 = 0 ∧ dst+8*j < B ∧
    l.writable (dst+8*j) ∧ l.readable (dst+8*j) := by
  have wr : l.writable (dst+8*j) := fun y lo hi => slot.own y (by omega) (by omega)
  refine ⟨?_,by simp [Nat.add_mod,slot.align],by have := slot.fit; omega,wr,?_⟩
  · intro b hb
    rw [Nat.add_assoc]
    exact slot.room _ (by omega)
  · intro y lo hi
    have atY := wr y lo hi
    have active : decide (l.i < l.a.n) = true := by
      simp only [Dense.ownsByte,Bool.and_eq_true] at atY
      exact atY.1
    simp only [Dense.readsByte,active,atY,Bool.true_or,Bool.and_true]

theorem store_seq (slot : Slot l (base+p.off) p.count) (fr : Fresh m)
    (ptr : regs (l.w m) f p.ptr = some base) (len : j+k = p.count)
    (live : ∀ t, j ≤ t → t < p.count → regs (l.w m) f (p.src t) = some (v t) ∧ v t < B)
    (code : l.body.drop f.pc = p.stores j k ++ tail) :
    ∃ u, ∃ g : Replay.Frame, Fresh u ∧ g.pc = f.pc+k ∧ l.body.drop g.pc = tail ∧
      regs (l.w u) g = regs (l.w m) f ∧
      stored l.h u = paint (base+p.off) v j k (stored l.h m) ∧
      snapshot l.h u = paint (base+p.off) v j k (snapshot l.h m) ∧
      ∀ n, run (l.w m) (n+k) f = run (l.w u) n g := by
  induction k generalizing j m f with
  | zero =>
    have zero (mem : ByteMemory) : mem = paint (base+p.off) v j 0 mem := by
      funext x
      rw [paint,ite_eq_right (by omega)]
    exact ⟨m,f,fr,rfl,code,rfl,zero _,zero _,fun _ => rfl⟩
  | succ k ih =>
    rw [Port.stores,List.cons_append] at code
    obtain ⟨fetch,next⟩ := access code
    have hj : j < p.count := by omega
    obtain ⟨cov,al,fit,wr,_⟩ := slot.word hj
    obtain ⟨src,small⟩ := live _ (Nat.le_refl j) hj
    obtain ⟨u,fr',st',sn',step⟩ := st (l := l) (m := m) (f := f) (off := p.off+8*j) ptr (Nat.add_assoc _ _ _).symm
      fit al wr cov fr src small fetch
    obtain ⟨z,g,fz,pc,rest,rf,hst,hsn,replay⟩ := ih (m := u) (f := f.adv) (j := j+1)
      fr' ptr (by omega) (fun t lo hi => live t (by omega) hi) next
    refine ⟨z,g,fz,?_,rest,rf,?_,?_,?_⟩
    · rw [pc,Replay.Frame.adv]; simp; omega
    · rw [hst,st',paint_step]
    · rw [hsn,sn',paint_step]
    · intro n
      rw [← Nat.add_assoc,step,replay]

theorem store_exit (slot : Slot l (base+p.off) p.count) (fr : Fresh m)
    (ptr : regs (l.w m) f p.ptr = some base)
    (live : ∀ t < p.count, regs (l.w m) f (p.src t) = some (v t) ∧ v t < B)
    (code : l.body.drop f.pc = p.stores 0 p.count ++ (none,.exit) :: tail)
    {fuel : Nat} (budget : p.count < fuel) :
    ∃ u g, run (l.w m) fuel f = some ⟨g,u⟩ ∧ g.pc = l.body.length ∧ Fresh u ∧
      stored l.h u = paint (base+p.off) v 0 p.count (stored l.h m) ∧
      snapshot l.h u = paint (base+p.off) v 0 p.count (snapshot l.h m) := by
  obtain ⟨u,g,fresh,_,rest,_,sto,snap,replay⟩ :=
    store_seq slot fr ptr (Nat.zero_add p.count) (fun t _ => live t) code
  specialize replay ((fuel-p.count-1)+1)
  rw [show fuel-p.count-1+1+p.count = fuel by omega] at replay
  exact ⟨u,_,replay.trans (leave (w := l.w u) (f := g) (access rest).1 rfl),rfl,fresh,sto,snap⟩

end ExpLUT.InitPTX
