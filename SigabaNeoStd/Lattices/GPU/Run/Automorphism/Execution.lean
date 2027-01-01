import SigabaNeoStd.Lattices.GPU.Run.Automorphism.Start
import SigabaNeoStd.Lattices.GPU.Run.Automorphism.Finish

namespace SigabaNeo.Lattices.GPU.Automorphism
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open SigabaNeo.Lattices.GPU.Pointwise (index)
variable {p : Param} {P : Machine (GridId p)} {t : GridId p} {L : Layout}
    {k x : ByteArray} {s : Thread} {i j : ℕ} {M N : Mem}


theorem lane (D : Device p P L k x) (hk : k.size = 8) (hx : x.size = 8*p.count)
    (t : GridId p) : Pointwise.Finished P t (compute p k x) := by
  let N := results P.init 0 (Pointwise.result p.count (compute p k x))
  obtain ⟨a,e,ha⟩ := boot (N := N) D t
  by_cases hi : index t < p.count
  · obtain ⟨b,f,hb⟩ := load (t := t) (N := N) D hk hi ha
    obtain ⟨c,g,hc⟩ := firstReverse (t := t) (M := P.init) (N := N) D hb
    obtain ⟨w,j,hw⟩ := exponent (t := t) (M := P.init) (N := N) D hc
    obtain ⟨y,l,hy⟩ := secondReverse (t := t) (M := P.init) (N := N) D hw
    obtain ⟨z,r,hz⟩ := store (t := t) D hx hi hy
    exact Pointwise.done (e.before (f.before (g.before (j.before (l.before r))))) hz (D.codeEq t) rfl
  · have guard : (if p.count ≤ index t then (1:UInt64) else 0) = 1 :=
      ite_eq_left (by omega)
    obtain ⟨z,r,hz⟩ := taken (R := ro 1) (M := P.init) (N := N) ha (D.codeEq t)
      (dest := 78) (p := 15) (v := 1) rfl (congrArg some guard) (by decide)
    refine Pointwise.done ?_ hz (D.codeEq t) rfl
    rw [Pointwise.idle hi]
    exact e.before r

theorem terminates (p : Param) (k x : ByteArray) (hk : k.size = 8) (hx : x.size = 8*p.count) :
    Block.semantics.Terminates automorphism_prog (some (Grid.config (Grid.blocksFor p.count)))
      p.params 2 1 ![k,x] (fun _ => 8) ByteArray.empty (Pointwise.sizes p.count)
      (fun _ => 8) 0 [] 0 (Pointwise.result p.count (compute p k x)) :=
  Pointwise.terminates (name := "lattice_ring_automorphism") (rev := false)
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ rfl rfl p.pos p.limit (fun d => lane d hk hx)

end SigabaNeo.Lattices.GPU.Automorphism
