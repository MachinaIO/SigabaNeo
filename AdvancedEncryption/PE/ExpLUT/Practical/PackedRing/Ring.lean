import PE.ExpLUT.Practical.PackedRing.CUDA
import PE.ExpLUT.Practical.PackedRing.Weight
import Mathlib.Data.Nat.ChineseRemainder

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
abbrev Buffer := ℕ → Row
def towers (big : Bool) := if big then basis else calendar.qPrimes
def modulus (big : Bool) := if big then calendar.Q else calendar.q
def width (big : Bool) := if big then 30 else 15
abbrev Model (big : Bool) := PolyM (modulus big)
variable {big : Bool} {x y : Buffer} {A B : Model big}

theorem length (big : Bool) : (towers big).length = width big := by cases big <;> rfl
theorem valid (hm : m ∈ towers big) : Valid m := by
  cases big; exact q_valid hm;exact hm
theorem divides (hm : m ∈ towers big) : m ∣ modulus big := by
  cases big; exact q_dvd hm;exact big_dvd hm

theorem positive (big : Bool) : 0 < modulus big := by
  cases big;exact odd_q.pos;exact big_pos

theorem prod_eq (big : Bool) : (towers big).prod = modulus big := by
  cases big
  · rfl
  · change (calendar.qPrimes ++ calendar.pPrimes).prod = calendar.p*calendar.q
    rw [List.prod_append,mul_comm];rfl

theorem ordered (big : Bool) : (towers big).Pairwise (· > ·) := by
  cases big
  · change calendar.qPrimes.Pairwise (· > ·);decide +kernel
  · exact decreasing

theorem pairwise (big : Bool) : (towers big).Pairwise Nat.Coprime :=
  (ordered big).imp_of_mem (fun a b h => coprime (valid a) (valid b) h.ne')

def cast (big : Bool) (hm : m ∈ towers big) : ZMod (modulus big) →+* ZMod m :=
  ZMod.castHom (divides hm) _

def Enc (big : Bool) (x : Buffer) (A : Model big) :=
  ∀ m (hm : m ∈ towers big), Coeff m (x m) (cast big hm ∘ A)
def Spectrum (big : Bool) (x : Buffer) (A : Model big) :=
  ∀ m (hm : m ∈ towers big), Slots m (x m) (cast big hm ∘ A)
def Canonical (big : Bool) (x : Buffer) := ∀ m ∈ towers big, Fits m N (x m)

theorem Enc.fits (h : Enc big x A) : Canonical big x := fun _ hm => (h _ hm).fits
theorem Spectrum.fits (h : Spectrum big x A) : Canonical big x := fun _ hm => (h _ hm).fits

def reconstruct (big : Bool) (v : Vec) : ℕ :=
  (Nat.chineseRemainderOfList v id (towers big) (pairwise big)).val

theorem reconstruct_eq (hm : m ∈ towers big) (v : Vec) :
    (reconstruct big v:ZMod m) = v m :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    ((Nat.chineseRemainderOfList v id (towers big) (pairwise big)).property m hm)

theorem encoding (hx : Canonical big x) : ∃ A, Enc big x A := by
  refine ⟨fun j => (reconstruct big (fun m => x m j) : ZMod (modulus big)),?_⟩
  intro m hm j
  exact ⟨hx _ hm _ j.isLt,by rw [Function.comp_apply,map_natCast,reconstruct_eq hm]⟩

def ntt (x : Buffer) : Buffer := fun m => cudaForward m (x m)
def intt (x : Buffer) : Buffer := fun m => cudaInverse m (x m)
def multiply (x y : Buffer) : Buffer := fun m => slotMul m (x m) (y m)
def permute (k : ℕ) (x : Buffer) : Buffer := fun m => slotAut k (x m)
def add (x y : Buffer) : Buffer := fun m i => plus m (x m i) (y m i)
def sub (x y : Buffer) : Buffer := fun m i => minus m (x m i) (y m i)

theorem Enc.forward (h : Enc big x A) : Spectrum big (ntt x) A :=
  fun _ hm => (h _ hm).cuda (valid hm)
theorem Spectrum.inverse (h : Spectrum big x A) : Enc big (intt x) A :=
  fun _ hm => (h _ hm).cuda (valid hm)

theorem decoding (hx : Canonical big x) : ∃ A, Spectrum big x A := by
  have hc : Canonical big (intt x) := by
    intro m hm
    obtain ⟨C,h⟩ := all_slots (valid hm) (hx m hm)
    exact (h.cuda (valid hm)).fits
  obtain ⟨A,h⟩ := encoding hc
  refine ⟨A,?_⟩
  intro m hm j
  have he := h.forward m hm j
  rw [ntt,intt,cuda_forward _ j.isLt] at he
  obtain ⟨C,hc'⟩ := all_slots (valid hm) (hx m hm)
  have hu := ((hc'.cuda (valid hm)).forward (valid hm) j).val.symm.trans (hc' j).val
  rw [hu] at he;exact he

theorem Spectrum.mul (h : Spectrum big x A) (g : Spectrum big y B) :
    Spectrum big (multiply x y) (negacyclicMul A B) := by
  intro m hm;rw [map_negacyclicMul]
  exact (h _ hm).mul (g _ hm) (valid hm)

theorem Spectrum.aut (h : Spectrum big x A) (hk : Odd k) :
    Spectrum big (permute k x) (autCoeffs N k A) := by
  intro m hm;rw [map_aut _ _ hk]
  exact (h _ hm).aut (valid hm) hk

theorem Enc.mul (h : Enc big x A) (g : Enc big y B) :
    Enc big (intt (multiply (ntt x) (ntt y))) (negacyclicMul A B) := (h.forward.mul g.forward).inverse
theorem Enc.aut (h : Enc big x A) (hk : Odd k) :
    Enc big (intt (permute k (ntt x))) (autCoeffs N k A) := (h.forward.aut hk).inverse

theorem Enc.add (h : Enc big x A) (g : Enc big y B) : Enc big (add x y) (A+B) := by
  intro m hm j
  simp only [Function.comp_apply,Pi.add_apply,map_add]
  exact (h m hm j).plus (g m hm j) (valid hm)

theorem Enc.sub (h : Enc big x A) (g : Enc big y B) : Enc big (sub x y) (A-B) := by
  intro m hm j
  simp only [Function.comp_apply,Pi.sub_apply,map_sub]
  exact (h m hm j).minus (g m hm j) (valid hm)

theorem Spectrum.add (h : Spectrum big x A) (g : Spectrum big y B) :
    Spectrum big (add x y) (A+B) := by
  intro m hm j
  simp only [nttAt,Function.comp_apply,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  exact (h m hm j).plus (g m hm j) (valid hm)

theorem Spectrum.sub (h : Spectrum big x A) (g : Spectrum big y B) :
    Spectrum big (sub x y) (A-B) := by
  intro m hm j
  simp only [nttAt,Function.comp_apply,Pi.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib]
  exact (h m hm j).minus (g m hm j) (valid hm)

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
