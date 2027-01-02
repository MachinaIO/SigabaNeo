import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVFrame
import SigabaNeoStd.GPU.PTX.Block.Sends

/-! # Assignments to the registers surviving a norm pass -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Pass (Saved liveAt)


set_option maxRecDepth 16384
set_option maxHeartbeats 4500000

variable {c i : ℕ}

theorem ti (h : i < 256) : (u i).toNat = i := toNat_ofNat_lt (by omega)
theorem tc (h : c < 2^64) : (u c).toNat = c := toNat_ofNat_lt h
theorem sk : (u (skipStore i)).toNat = skipStore i :=
  toNat_ofNat_lt (by unfold skipStore bit; split <;> decide)
theorem st (h : i < 256) : (u (storeAt i)).toNat = storeAt i :=
  toNat_ofNat_lt (by unfold storeAt; omega)
theorem ld (h : i < 256) : (u (loadAt i)).toNat = loadAt i :=
  toNat_ofNat_lt (by unfold loadAt; omega)
theorem ot : (u (noTree i)).toNat = noTree i :=
  toNat_ofNat_lt (by unfold noTree bit; split <;> decide)
theorem np : (u (noPost i)).toNat = noPost i :=
  toNat_ofNat_lt (by unfold noPost bit; split <;> decide)

theorem paired (pc r q : ℕ) (x : ℤ) (ρ : Saved) (i : ℕ) :
    unpackRegs (liveAt (pair pc r q) x ρ i) =
      (r,lo x)::(q,hi x)::unpackRegs (Pass.list ρ i) := by
  simp only [liveAt,pair,unpackRegs,List.map_cons,word_lo,word_hi]

theorem firstInWire {c i : ℕ} (hc : c < 2^64) (h : i < 256) (a b : ℕ → ℤ) :
    unpackRegs (Pass.list (firstIn c a b) i) =
      [(10,i),(7,c),(32,(lo (a i))),(81,(hi (a i))),
       (82,(lo (b i))),(83,(hi (b i))),(2,i)] := by
  simp only [firstIn,Pass.list,unpackRegs,List.map_cons,List.map_nil,
    word_lo,word_hi,ti h,tc hc]

theorem firstSyncWire {c i : ℕ} (hc : c < 2^64) (h : i < 256) (a b : ℕ → ℤ) :
    unpackRegs (Pass.list (firstSync c a b) i) =
      [(239,skipStore i),(243,storeAt i),(242,1024),(244,i),
       (7,c),(32,(lo (a i))),(81,(hi (a i))),(82,(lo (b i))),
       (83,(hi (b i))),(2,i)] := by
  simp only [firstSync,Pass.list,unpackRegs,List.map_cons,List.map_nil,
    word_lo,word_hi,sk,st h,ti h,tc hc]
  rfl

theorem firstOutWire {c i : ℕ} (hc : c < 2^64) (h : i < 256) (a b : ℕ → ℤ) :
    unpackRegs (Pass.list (firstOut c a b) i) =
      [(239,skipStore i),(243,storeAt i),(246,loadAt i),(247,noTree i),
       (7,c),(32,(lo (a i))),(81,(hi (a i))),(82,(lo (b i))),
       (83,(hi (b i))),(2,i)] := by
  simp only [firstOut,Pass.list,unpackRegs,List.map_cons,List.map_nil,
    word_lo,word_hi,sk,st h,ld h,ot,tc hc,ti h]

theorem crossInWire {c i : ℕ} (hc : c < 2^64) (h : i < 256) (b : ℕ → ℤ) :
    unpackRegs (Pass.list (crossIn c b) i) =
      [(338,1),(239,skipStore i),(243,storeAt i),(246,loadAt i),
       (247,noTree i),(324,noPost i),(7,c),(82,(lo (b i))),
       (83,(hi (b i))),(2,i)] := by
  simp only [crossIn,crossOut,Pass.list,unpackRegs,List.map_cons,List.map_nil,
    word_lo,word_hi,sk,st h,ld h,ot,np,tc hc,ti h]
  rfl

theorem crossOutWire {c i : ℕ} (hc : c < 2^64) (h : i < 256) (b : ℕ → ℤ) :
    unpackRegs (Pass.list (crossOut c b) i) =
      [(239,skipStore i),(243,storeAt i),(246,loadAt i),(247,noTree i),
       (324,noPost i),(7,c),(82,(lo (b i))),(83,(hi (b i))),
       (2,i)] := by
  simp only [crossOut,Pass.list,unpackRegs,List.map_cons,List.map_nil,
    word_lo,word_hi,sk,st h,ld h,ot,np,tc hc,ti h]

theorem lastInWire {c i : ℕ} (hc : c < 2^64) (h : i < 256) :
    unpackRegs (Pass.list (lastIn c) i) =
      [(239,skipStore i),(243,storeAt i),(246,loadAt i),(247,noTree i),
       (324,noPost i),(7,c),(2,i)] := by
  simp only [lastIn,Pass.list,unpackRegs,List.map_cons,List.map_nil,
    sk,st h,ld h,ot,np,tc hc,ti h]

theorem lastOutWire {c i : ℕ} (hc : c < 2^64) :
    unpackRegs (Pass.list (lastOut c) i) =
      [(324,noPost i),(7,c)] := by
  simp only [lastOut,Pass.list,unpackRegs,List.map_cons,List.map_nil,
    np,tc hc]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
