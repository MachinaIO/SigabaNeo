import PE.ExpLUT.Practical.CircuitUniformGaussian

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace RingNet
open ExpLUTSaved.Uniform.Net FinitePE
variable {α β S : Type} {n k q : ℕ} {G H : Ctx S}

abbrev Ref (G : Ctx S) := Σ a, Known G a

def Encoded (c : Codec α) (G : Ctx S) (x : S → α) :=
  Σ' os : List (Ref G), ∀ t, os.map (fun a => a.1 t) = c.code.enc (x t)

def se (c : Codec α) : Stable (S := S) (Encoded c) := by
  rintro _ H e _ ⟨os,h⟩
  refine ⟨os.map (fun a => ⟨a.1,a.2.inc e⟩),fun t => ?_⟩
  rw [List.map_map]
  exact h t

variable {a : Codec α} {b : Codec β} {x : S → α} {y : S → β}
def pair (h : Encoded a G x) (k : Encoded b G y) :
    Encoded (a.pair b) G (fun t => (x t,y t)) := by
  obtain ⟨os,e⟩ := h
  obtain ⟨ts,f⟩ := k
  refine ⟨os++ts,fun t => ?_⟩
  rw [List.map_append,e,f]
  rfl

def encodeVec {z : S → Fin n → α} (h : ∀ i, Encoded a G (fun t => z t i)) :
    Encoded (a.vec n) G z := by
  let l := Enum.list (α := Fin n)
  refine ⟨l.flatMap (fun i => (h i).1),fun t => ?_⟩
  change _ = (l.map (z t)).flatMap a.code.enc
  simp only [List.map_flatMap,List.flatMap_map,fun i => (h i).2]

def packed {x : S → ℕ} (w : Word G x) (k : ℕ) :
    Σ' os : List (Ref G),
      ∀ t, os.map (fun a => a.1 t) = SigabaNeo.Tape.Reject.msbBits k (x t) := by
  refine ⟨(List.range k).reverse.map fun i => ⟨_,w i⟩,fun t => ?_⟩
  rw [List.map_map]
  have e := (Noise.packed_eq x k t).trans (CDT.msb_actual _ _)
  rw [Noise.Packed,List.map_map] at e
  exact e

def encodePoly (hp : 0 < q) (hq : q ≤ 2^k) {z : S → Fin n → ZMod q}
    (h : Vec n Z G z) : Encoded (Codec.poly n q k hp hq) G z := by
  unfold Codec.poly
  apply encodeVec
  intro i
  exact packed (h i) k

end RingNet
end ExpLUTSaved.Uniform
