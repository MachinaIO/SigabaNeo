import SigabaNeoStd.GPU.PTX.Block.View
import SigabaNeoStd.GPU.PTX.Block.Group

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! Readback and write certificates shared by parallel kernels. -/

variable {I O : ℕ} {L : PtxHeapLayout I O} {params : List UInt64}
  {ins : Fin I → ByteArray} {sizes : Fin O → ℕ} {e : Env Reg Loc} {M N : Mem}

def changed (O : ℕ) (sizes : Fin O → ℕ) (l : Loc) : Prop :=
  stat l ∨ ∃ i : Fin O, bytes (6+i.val) 0 (sizes i) l

def results (base : Mem) (status : UInt32) (outs : Fin O → ByteArray) : Mem
  | .heap 5 j => .num (bits status.toNat (8*j) 8)
  | .heap (k+6) j => if h : k < O then .num ((outs ⟨k,h⟩).data.getD j 0).toNat else base (.heap (k+6) j)
  | l => base l

theorem results_view (base : Mem) (status : UInt32) (outs : Fin O → ByteArray)
    (i : Fin O) (j : ℕ) : results base status outs (.heap (6+i.val) j) =
      .num ((outs i).data.getD j 0).toNat := by
  rw [Nat.add_comm]
  simp [results,i.isLt]

theorem results_ok {status : UInt32} {outs : Fin O → ByteArray} {T : Type} {thread : T → Thread}
    (hs : ∀ i, (outs i).size = sizes i)
    (h : ∀ l, changed O sizes l → results M status outs l = N l) :
    Readback ⟨thread,N⟩ sizes status outs := by
  constructor
  · intro j hj
    exact (h _ (.inl ⟨j,hj,by simp⟩)).symm.trans (by rfl)
  · intro i
    exact ⟨hs i,fun j hj => (h _ (.inr ⟨i,j,hj,by simp⟩)).symm.trans (results_view _ _ _ i j)⟩

theorem changed.writable {T : Type} {P : Machine T} {l : Loc} (h : changed O sizes l) :
    writable P O l := by
  rcases h with ⟨j,_,rfl⟩|⟨i,j,_,rfl⟩
  · rfl
  · simp [Block.writable,isWritableAllocIdx, i.isLt]

theorem changed.free {l : Loc} (h : changed O sizes l) : ¬ro O l := by
  rcases h with ⟨j,_,rfl⟩|⟨i,j,_,rfl⟩
  · simp [ro,isWritableAllocIdx]
  · simp [ro,isWritableAllocIdx,i.isLt]

theorem View.statusStore (v : View e M L params ins sizes) (base : Mem)
    (outs : Fin O → ByteArray) :
    Store e (results base 0 outs) (.sp .global) 4 (u L.statusAddr).toNat 0 stat := by
  apply Store.of_map v.status
  · intro a b h
    simpa using h
  · exact fun _ => Iff.rfl
  · intro j _; rw [Nat.zero_add]; rfl

theorem View.store (v : View e M L params ins sizes) {outs : Fin O → ByteArray}
    {status : UInt32} {base : Mem} {i : Fin O} {o w : ℕ}
    (hw : w = 4 ∨ w = 8) (ho : o % w = 0) (hi : o+w ≤ sizes i)
    (x : ℕ) (value : ∀ j < w, ((outs i).data.getD (o+j) 0).toNat =
      bits (x % 2^(8*w)) (8*j) 8) :
    Store e (results base status outs) (.sp .global) w (addPtr (L.outAddrs i) o).toNat x
      (bytes (6+i.val) o w) := by
  apply Store.of_map (v.write i w o hw ho hi)
  · intro a b h
    simpa using h
  · exact fun _ => Iff.rfl
  · intro j hj
    rw [results_view,value _ hj]

theorem Load.transport {R S : Loc → Prop} {sp : Win} {w a v : ℕ}
    (h : Load e R M sp w a v) (inc : ∀ l, R l → S l)
    (same : ∀ l, R l → M l = N l) : Load e S N sp w a v := by
  obtain ⟨ls,access,len,reads,vb,val⟩ := h
  exact ⟨ls,access,len,fun l hl => inc _ (reads _ hl),vb,fun j l hl =>
    (same _ (reads _ (List.mem_of_getElem? hl))).symm.trans (val j l hl)⟩

theorem bytes.cover {n k : ℕ} (l : Loc) :
    bytes k 0 (4*n) l ↔ ∃ i < n, bytes k (4*i) 4 l := by
  constructor
  · rintro ⟨j,h,rfl⟩
    exact ⟨j/4,by omega,j%4,by omega,by simp [Nat.div_add_mod]⟩
  · rintro ⟨i,hi,j,hj,rfl⟩
    exact ⟨4*i+j,by omega,by simp⟩

theorem bytes.unique {w k i j : ℕ} {l : Loc} (h : bytes k (w*i) w l)
    (h' : bytes k (w*j) w l) : i = j := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,eq⟩ := h'
  have off := (Loc.heap.inj eq).2
  rcases lt_trichotomy i j with less|same|more
  · have h := Nat.mul_le_mul_left w less
    rw [Nat.mul_succ] at h
    omega
  · exact same
  · have h := Nat.mul_le_mul_left w more
    rw [Nat.mul_succ] at h
    omega

end PtxSym.Block
