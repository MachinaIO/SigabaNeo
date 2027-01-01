import SigabaNeoStd.Lattices.GPU.Run.Product.RowsLoop
import SigabaNeoStd.Lattices.GPU.Run.Product.RowsStore

namespace SigabaNeo.Lattices.GPU.Product
open PtxSym PtxSym.Grid SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


private theorem rowDotProductOk : KernelOk rowDotProduct_prog.decoded rowDotProduct_kernel.body
    "lattice_bgv_ks_mul_rns64_param_0" "lattice_bgv_ks_mul_rns64_param_1" "lattice_bgv_ks_mul_rns64_param_2"
    "lattice_bgv_ks_mul_rns64_param_3" "lattice_bgv_ks_mul_rns64_param_4" "lattice_bgv_ks_mul_rns64_param_5" := by
  check_abi rowDotProduct_prog rowDotProduct_kernel


private theorem pairedRows {L : Lane} (h : L.Valid) :
    (Partition.rows L.n 2 h.range.width_pos
      (paired raw L.d L.n L.digits L.weights (wordAt (L.ins 2)))).writes L.i = L.writes := by
  have hi := h.lane
  have h1 : (L.n+L.i) % L.n = L.i := by
    rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]
  simp only [Partition.rows, ite_eq_left hi, show List.range 2 = [0,1] by decide, List.map_cons,
    List.map_nil, zero_mul, zero_add, one_mul, paired, h1, Nat.mod_eq_of_lt hi,
    ite_eq_right (show ¬ L.n+L.i < L.n by omega), Lane.writes, Lane.sum, Lane.q, Lane.r]

theorem pairedTerminates {d e : ℕ} (h : Range e) (hp : 0 < d) (hd : d < 2^32)
    (hb : 2*d*width e < 2^60) (ins : Fin 3 → ByteArray)
    (hsz : ∀ j, (ins j).size = 8*pairedSizes d e j) :
    Grid.semantics.Terminates rowDotProduct_prog (some (config (blocksFor (width e)))) (pairedParams d e)
      3 1 ins (fun _ => 8) ByteArray.empty (fun _ => 8*(2*width e)) (fun _ => 8) 0 [] 0
      (fun _ => ofWords (2*width e)
        (paired raw d (width e) (wordAt (ins 0)) (wordAt (ins 1)) (wordAt (ins 2)))) := by
  refine terminates_partition rowDotProductOk (initialRegs := entryRegs true)
    (fun t => starts (rev := true) rfl t) h.width_pos h.grid _ _ ins hsz
    (paired raw d (width e) (wordAt (ins 0)) (wordAt (ins 1)) (wordAt (ins 2))) _
    (ofWords_size _ _) (ofWords_get _ _) (.rows _ 2 h.width_pos _) ?_
  intro Q WL pA iD oD inA outA sA X c t hc ht s hs
  let L : Lane := ⟨d,e,c,t,ins,inA,outA⟩
  have H : L.Valid := ⟨h,hp,hd,active hc ht,hb⟩
  obtain ⟨a,ra,ha⟩ := pairedStart H X hs
  obtain ⟨b,rb,hb⟩ := pairedLoop H X ha
  obtain ⟨v,rv,hv⟩ := pairedTail H X hb
  have hz := (pairedStore H X hv).prepend (ra.andThen (rb.andThen rv))
  rw [← pairedRows H] at hz
  exact hz

end SigabaNeo.Lattices.GPU.Product
