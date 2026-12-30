import SigabaNeoStd.Lattices.GPU.Run.Switching.Snapshots

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32000
set_option maxHeartbeats 1800000


open Coop

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}


/-! At the last release the only remaining instruction in each lane
is the real exit. The counter has returned to its initial zero. -/

def Device.drain (D : Device p P x L) (M : Mem) : Job P false where
  prev := D.four.gate
  next := .empty P false
  live := false
  read _ := bytes 6 0 (8*p.outLen)
  write _ := blank
  result _ := blank
  written _ _ := id
  source := M
  target := M

theorem drainSeparate (D : Device p P x L) (M : Mem) :
    Separate P 1 (D.drain M).read (D.drain M).write := by
  refine ⟨fun _ _ e => e.elim,?_,fun _ _ _ e => e.elim⟩
  intro c l r
  rcases r with ⟨_,_,rfl⟩|e
  · rintro ⟨_,_,e⟩;cases e
  · exact e.elim

theorem drainResume (D : Device p P x L) (M : Mem) : (D.drain M).Resume := by
  intro c z _ ready
  let y : State (GridId p) := Block.advance z
  have last : At c y (exitPC m-1+1) (doneRegs p) := D.four.leave ready
  rw [show exitPC m-1+1 = exitPC m by cases m <;> rfl] at last
  let stop : State (GridId p) :=
    ⟨fun t => {y.thread t with pc := (P.env t).code.length},y.mem⟩
  refine ⟨stop,?_,fun _ e => e.elim,?_⟩
  · refine blockLanes (x := y) D.geometry (fun _ => blank) (fun _ => blank)
      (fun _ _ _ h => h.elim)
      (fun _ => ⟨fun h => h.elim,fun ⟨_,_,h⟩ => h.elim⟩)
      (fun _ _ _ _ _ e => e.elim) ?_ (fun _ _ => Or.inl rfl)
    intro t ht
    apply Lane.exit (last t ht).1
    rw [(last t ht).2.1,D.codeEq]
    cases m <;> rfl
  · change EndBlock P c stop
    exact fun t ht => ⟨rfl,(last t ht).1⟩

def views (p : Param m) (x : Data) : Fin 1 → ByteArray :=
  fun _ => ofWords p.outLen (p.output x)

theorem complete (D : Device p P x L) {z : State (GridId p)}
    (ready : Held D.four.gate z) (zero : Has z.mem (base false))
    (words : ∀ i < p.outLen, hasWord z.mem 6 i (p.output x i)) :
    Total P 1 (fun y => Ended P y ∧ Readback y p.sizes 0 (views p x)) z := by
  refine Job.finish (J := D.drain z.mem) D.geometry p.small (drainSeparate D _) rfl
    zero (fun _ _ _ => rfl) ready (drainResume D _) ?_
  intro y status out ended
  refine ⟨ended,status,?_⟩
  intro b
  obtain rfl := Subsingleton.elim b 0
  refine ⟨ofWords_size _ _,?_⟩
  intro j hj
  change j < 8*p.outLen at hj
  have u : j/8 < p.outLen := by omega
  have v : j%8 < 8 := by omega
  have eq := (out 0).old (.heap 6 j) ⟨j,hj,by simp⟩ (fun h => h.elim)
  change z.mem (.heap 6 j) = y.mem (.heap 6 j) at eq
  change y.mem (.heap 6 j) = .num ((ofWords p.outLen (p.output x)).data.getD j 0).toNat
  rw [← eq]
  have word := words _ u _ v
  have val := ofWords_byte (p.output x) u v
  rw [Nat.div_add_mod] at word val
  rw [word,val]

end SigabaNeo.Lattices.GPU.Switching
