import PE.ExpLUT.Practical.CircuitUniformTransferTime
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

open Turing.MultiTapeTM ComputableTidilyInPolyTime Batch.Macro
variable {α β : Type} {E : α ↪ List Bool} {D : β ↪ List Bool}
variable {f g : α → List Bin} {d e l : α → ℕ}

theorem msb_pt (p : Num E d) (q : Num E e) :
    ComputableTidilyInPolyTime (fun x => msbBits (d x) (e x)) E encBits := by
  have v (x : α) : msbBits (d x) (e x) =
      (List.range (d x)).reverse.map (fun j => (e x).testBit j) := by
    have z := (Noise.packed_eq e (d x) x).trans (CDT.msb_actual _ _)
    simpa only [Noise.Packed,List.map_map,Function.comp_def] using z.symm
  simp only [v]
  apply mapToBitsWithInput (enc := encUnary)
  · exact (listReverse _).comp (range.comp p)
  · exact binary_testBit ((unary_to_binary.comp q).comp (by fun_prop)) (by fun_prop)

theorem test_index (a z : ℕ) (w : List Bool) :
    tests a z w = (List.range w.length).flatMap fun i => [test (a+i) z (w.getD i false)] := by
  have h (l : List ℕ) : l.flatMap (fun i => [test (a+i) z (w.getD i false)]) =
      l.map (fun i => test (a+i) z (w.getD i false)) := by induction l <;> simp_all
  rw [h]
  apply List.ext_getElem
  · simp [tests]
  · intro i hi hj
    have h : i < w.length := by simpa using hj
    simp [tests,List.getD,h]

theorem Emits.matches (p : Num E d) (q : Num E e) {c : α → List Bool}
    (bits : ComputableTidilyInPolyTime c E encBits) :
    Emits E (fun x => equal (d x) (e x) (c x)) := by
  have a : Emits E (fun x => tests (d x) (e x) (c x)) := by
    simp only [test_index]
    refine Emits.forAll (length_bits_comp bits) ?_
    have l : Num (encPair E encUnary) (fun x => d x.1+x.2) :=
      unary_add.comp (prod (ComputableTidilyInPolyTime.comp p (by fun_prop)) (by fun_prop))
    have r : Num (encPair E encUnary) (fun x => e x.1) :=
      ComputableTidilyInPolyTime.comp q (by fun_prop)
    have b : ComputableTidilyInPolyTime (fun x : α × ℕ => (c x.1).getD x.2 false)
        (encPair E encUnary) encBool :=
      (bitsGetD false).comp (prod (bits.comp (by fun_prop)) (by fun_prop))
    have h (x : α × ℕ) : [test (d x.1+x.2) (e x.1) ((c x.1).getD x.2 false)] =
        if (c x.1).getD x.2 false then [test (d x.1+x.2) (e x.1) true]
        else [test (d x.1+x.2) (e x.1) false] := by cases (c x.1).getD x.2 false <;> rfl
    simp only [h]
    exact Emits.alt b (Emits.one r l (Recipe.table fun x y => x && (y == true)) r)
      (Emits.one r l (Recipe.table fun x y => x && (y == false)) r)
  exact (Emits.one (const 0) (const 0) (Recipe.table fun _ _ => true) q).cat a

end ExpLUTSaved.Uniform.Depth
