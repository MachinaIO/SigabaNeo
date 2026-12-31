import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Attempt

/-!
# The 128 candidate slots of the offline tape

Every slot reads its own array of white warps and its own 192-bit coin.
The order of the slots determines which complete candidate wins.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open Cslib Transform PtxSym SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix

variable {C : Context} {r : C.Input} {b w : ℕ} {pub : Public w} {t : Secret w}

open Stream

variable {key aux : Tiles C (w*136)} {z : Prepared C w}

def slot (b : ℕ) (key aux : Tiles C (w*136)) (z : Prepared C w)
    (a : Feed C (Layout.perturbWords b w)) (later : Candidate C w) : Candidate C w :=
  bind4 (key.cat aux) (z.cat (correctionCoin (lastPart a)))
    (whiteArray b w (firstPart a)) later fun pair data x y ↦
      chooseProposal b (highPart pair) (lowPart pair) (highPart data) (lowPart data) x y

theorem slot_eq (h : Generated b pub t)
    {a : Feed C (Layout.perturbWords b w)} {v : Words64 (Layout.perturbWords b w)}
    {later : Candidate C w} {tail : Option (Generated.Coordinates w)}
    (hk : key.bits r = secretBits t)
    (hd : aux.bits r = tiles auxTable finProdFinEquiv (keyLimb 1811939329 t))
    (hz : z.bits r = preparedBits t)
    (ha : Reads r a v) (hl : Represents r later (rowBits finSumFinEquiv) tail) :
    Represents r (slot b key aux z a later) (rowBits finSumFinEquiv)
      ((Run.proposal h (Layout.proposal b w v)).getD tail) := by
  let q := Layout.proposal b w v
  have hw : Represents r (whiteArray b w (firstPart a)) (rowBits finSumFinEquiv)
      (Run.white h q.1) :=
    whiteArray_eq h (v := fun i ↦ v (i.castAdd 3)) (fun i ↦ ha _)
  have hc : ((correctionCoin (lastPart a)).bits r).toNat = (coin3 (triple q.2)).val :=
    correctionCoin_eq (v := q.2) (fun i ↦ ha _)
  obtain ⟨D,s,p,d,x,y,hp,he,hx,hy,hs⟩ := bind4_view (key.cat aux)
    (z.cat (correctionCoin (lastPart a))) (whiteArray b w (firstPart a)) later
    (fun pair data x y ↦
      chooseProposal b (highPart pair) (lowPart pair) (highPart data) (lowPart data) x y) r
  rw [Word.bits_cat, hk, hd] at hp
  rw [Word.bits_cat, hz] at he
  exact (chooseProposal_eq h (highPart_eq hp) (lowPart_eq hp) (highPart_eq he)
    (by rw [lowPart_eq he, hc]) (hw.transport hx) (hl.transport hy)).transport hs

def candidates (b : ℕ) (key aux : Tiles C (w*136)) (z : Prepared C w) :
    (n : ℕ) → (Fin n → Feed C (Layout.perturbWords b w)) → Candidate C w
  | 0, _ => halt _ false
  | n+1, a => slot b key aux z (a 0) (candidates b key aux z n (Fin.tail a))

theorem candidates_eq (h : Generated b pub t) {n : ℕ}
    {a : Fin n → Feed C (Layout.perturbWords b w)}
    {v : Fin n → Words64 (Layout.perturbWords b w)}
    (hk : key.bits r = secretBits t)
    (hd : aux.bits r = tiles auxTable finProdFinEquiv (keyLimb 1811939329 t))
    (hz : z.bits r = preparedBits t)
    (ha : ∀ i, Reads r (a i) (v i)) :
    Represents r (candidates b key aux z n a) (rowBits finSumFinEquiv)
      (Run.first (Run.proposal h) n (Layout.proposal b w ∘ v)).join := by
  induction n with
  | zero => exact Represents.failure r _
  | succ n ih =>
    rw [candidates, Run.first]
    have he := slot_eq h hk hd hz (ha 0) (ih (a := Fin.tail a) (v := Fin.tail v)
      (fun i ↦ ha i.succ))
    simp only [Function.comp_apply]
    cases hh : Run.proposal h (Layout.proposal b w (v 0)) <;> rw [hh] at he <;> exact he

def offlineArray (b : ℕ) (key aux : Tiles C (w*136)) (z : Prepared C w)
    (a : Feed C (128*Layout.perturbWords b w)) : Candidate C w :=
  candidates b key aux z 128 (eachPart a)

theorem offlineArray_eq (h : Generated b pub t)
    {a : Feed C (128*Layout.perturbWords b w)} {v : Words64 (128*Layout.perturbWords b w)}
    (hk : key.bits r = secretBits t)
    (hd : aux.bits r = tiles auxTable finProdFinEquiv (keyLimb 1811939329 t))
    (hz : z.bits r = preparedBits t) (ha : Reads r a v) :
    Represents r (offlineArray b key aux z a) (rowBits finSumFinEquiv)
      (Run.perturb h (Layout.rows 128 (Layout.proposal b w) v)) :=
  candidates_eq h (v := fun i j ↦ v (finProdFinEquiv (i,j))) hk hd hz (fun _ _ ↦ ha _)

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
