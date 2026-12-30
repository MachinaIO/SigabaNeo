import SigabaNeoStd.Lattices.GPU.Run.Gather.Address

namespace SigabaNeo.Lattices.GPU.Gather
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Raw

variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N : Mem} {j : ℕ}

theorem input (D : Device p P L f) (h : Active t f) :
    Load (P.env t) (Block.ro 1) P.init .generic p.width
      (source t L f).toNat (value t f).toNat := by
  exact Raw.load (D.heap t) p.hw 1 (f := f.src) rfl
    ((pair_lt h.1 h.2).trans_le p.capacity)

theorem output (D : Device p P L f) (h : Active t f) :
    Store (P.env t) (results P.init 0 (fun _ : Fin 1 => p.output f)) .generic p.width
      (destination t L).toNat (value t f).toNat (chunk t) := by
  have wr := Raw.store (f := p.get f) (D.heap t) p.hw rfl h.2
  rw [Param.get,ite_eq_left h.1] at wr
  exact wr

theorem read (D : Device p P L f) (ha : Active t f) (h : Abs s 84 (readRegs t L f)) :
    ∃ a, LaneOf P t f s a blank ∧ Abs a 89 (readValue t L f) := by
  have rd := input D ha
  refine widthBranch (flag := 79) (σ := readValue t L f) h (D.codeEq t) p.hw
    rfl rfl rfl rfl (fun _ h => h.elim) ?_ ?_ <;>
    intro hw a ha <;> rw [hw] at rd <;>
    exact straight ha (D.codeEq t) (D.window t) 1 [value t f] (readValue t L f) rfl ⟨rd,by live⟩

theorem target (D : Device p P L f) (h : Abs s 89 (readValue t L f)) :
    ∃ a, LaneOf P t f s a blank ∧ Abs a 96 (writeRegs t L f) := by
  have ex : u p.width*u (k t)+u (L.outAddrs 0)+0*u (p.width*1*p.degree)+
      (0-0*1)*u (p.width*p.degree) = destination t L := by
    simp only [destination,addPtr,UInt64.zero_mul,UInt64.sub_zero,UInt64.add_zero,← UInt64.ofNat_mul]
    exact UInt64.add_comm _ _
  exact straight h (D.codeEq t) (D.window t) 7 [] (writeRegs t L f) rfl
    ⟨congrArg some (eqWidth p.hw),congrArg some ex,by live⟩

theorem write (D : Device p P L f) (ha : Active t f) (h : Abs s 96 (writeRegs t L f)) :
    ∃ a, LaneOf P t f s a (writes t f) ∧ Abs a 101 tailRegs := by
  have wr := output D ha
  have eq : written [chunk t] = writes t f := by
    funext l
    simp [written,blank,writes,ha]
  have ok : ∀ l, written [chunk t] l → ¬Block.ro 1 l := eq.symm ▸ free t f
  rw [← eq]
  refine widthBranch (flag := 87) (σ := tailRegs) h (D.codeEq t) p.hw
    rfl rfl rfl rfl ok ?_ ?_ <;> intro hw a ha <;> rw [hw] at wr <;>
    exact block ha (D.codeEq t) (D.window t) 1 [] [chunk t] tailRegs rfl ok ⟨wr,by live⟩

def Finished (P : Machine (Id p)) (t : Id p) (f : Data) :=
  ∃ a, LaneOf P t f (P.env t).start a (writes t f) ∧
    a.pc = (P.env t).code.length ∧ a.fault = false

theorem finish (D : Device p P L f) {ρ : SymRegs}
    (run : LaneOf P t f (P.env t).start s (writes t f)) (hs : Abs s 104 ρ) :
    Finished P t f := by
  have e : (P.env t).code[s.pc]? = some (none,.exit) := by rw [D.codeEq t,hs.2.1];rfl
  exact ⟨_,run.after (Lane.exit hs.1 e) (free t f),rfl,hs.1⟩

theorem idle (D : Device p P L f) {ρ : SymRegs} {pc pred : ℕ}
    (run : LaneOf P t f (P.env t).start s blank) (hs : Abs s pc ρ)
    (instr : code[pc]? = some (some (pred,true),.bra 104)) (test : look ρ pred = some 1)
    (off : ¬ Active t f) : Finished P t f := by
  obtain ⟨a,r,h⟩ := taken (R := Block.ro 1) (M := P.init)
    (N := results P.init 0 (fun _ : Fin 1 => p.output f)) hs (D.codeEq t) instr test (by decide)
  have eq : writes t f = blank := by funext l;simp [writes,blank,off]
  exact finish D (by rw [eq];exact run.before r) h

theorem lane (D : Device p P L f) (t : Id p) : Finished P t f := by
  obtain ⟨b,r,hb⟩ := boot D t
  by_cases hi : f.index.toNat < p.count
  · obtain ⟨a,r₁,ha⟩ := checkLane D hb hi
    by_cases hk : k t < p.degree
    · have hit : Active t f := ⟨hi,hk⟩
      obtain ⟨b,r₂,hb⟩ := active D ha hk
      obtain ⟨c,r₃,hc⟩ := descriptors D hb
      obtain ⟨d,r₄,hd⟩ := columns D hc hi
      obtain ⟨e,r₅,he⟩ := address D hd hi
      obtain ⟨y,r₆,hy⟩ := read D hit he
      obtain ⟨z,r₇,hz⟩ := target D hy
      obtain ⟨u,r₈,hu⟩ := write D hit hz
      obtain ⟨v,r₉,hv⟩ := straight (R := Block.ro 1) (M := P.init)
        (N := results P.init 0 (fun _ : Fin 1 => p.output f))
        hu (D.codeEq t) (D.window t) 3 [] [] rfl ⟨rfl,trivial⟩
      exact finish D (r.before (r₁.before (r₂.before (r₃.before (r₄.before
        (r₅.before (r₆.before (r₇.before (r₈.after r₉ (free t f)))))))))) hv
    · apply idle D (r.before r₁) ha (pred := 25) rfl _ (fun h => hk h.2)
      change some (if p.degree ≤ k t then (1:UInt64) else 0) = some 1
      rw [ite_eq_left (Nat.le_of_not_lt hk)]
  · apply idle D r hb (pred := 18) rfl _ (fun h => hi h.1)
    change some (if p.count ≤ f.index.toNat then (1:UInt64) else 0) = some 1
    rw [ite_eq_left (Nat.le_of_not_lt hi)]

theorem execute {clear : Bool} (D : Device p P L f) (ok : p.Valid clear f)
    (zeroed : (p.bind clear).clear = true → ∀ j, P.init (.heap 6 j) = .num 0) :
    Executes P p.sizes 0 (fun _ => p.output f) := by
  have go := lane D
  unfold Finished at go
  choose stop run halt using go
  let W (l : Loc) := ∃ t : Id p, writes t f l
  let last : State (Id p) := ⟨stop,results P.init 0 (fun _ : Fin 1 => p.output f)⟩
  have per : Spec P (fun _ => True) 0 (Block.ro 1) W (initial P) last :=
    lanes id (fun t => writes t f) (by simp) Function.injective_id (fun _ => Iff.rfl)
      (fun t => free t f) (fun _ _ _ => unique) run (fun t _ => .inl (halt t).1)
  refine per.readback D.codeEq (by decide) ?_ halt D.zero
    (fun _ => Raw.length p.hw p.degree _) (fun _ _ => rfl) ?_
  · rintro _ ⟨_,_,_,_,rfl⟩;rfl
  · intro i j hj hw
    fin_cases i
    obtain ⟨hd,hj'⟩ := uncovered hj ok hw
    rw [hj']
    exact zeroed hd j

theorem terminates (p : Param) (f : Data) {clear : Bool} (h : p.Valid clear f) :
    (p.bind clear).Executes (p.call f) gather_kernel ByteArray.empty (Reply.single 0 (p.output f)) := by
  refine ⟨p.dim.gx,p.dim.gy,p.dim.gz,p.dim.bx,Nat.zero_lt_one,Nat.zero_lt_one,?_⟩
  intro L ok scratch outs
  exact ⟨admission ok, execute (device ok) h
    (fun e j => Native.cleared (d := gather_kernel) ok e j)⟩

end SigabaNeo.Lattices.GPU.Gather
