import PE.ExpLUT.Practical.CircuitUniformExecute

/-! Full tape replay at every positive depth, independently of which
stage and retry protocol the public tape selects. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

open Variable (Header)
open Param (Rotation)
open Turing.MultiTapeTM BlockSampler
variable {p : Params} {J : KeyNet.InputData p} {f : Factors}
  (h : FinitePE.Fits p) (a : Extension.Profile) (z : Initialized J.profile f)

open Assembler (decode unary)
open Batch.Macro

theorem coins (m r : ℕ) (l : List Bool) :
    (decode (unary m ++ unary r ++ l)).coins = m := by
  simp only [decode,List.append_assoc,Assembler.num_unary]

theorem Scan.coins_eq (v : Scan) (m t : ℕ) (c : Call) :
    (decode (v.link m t c)).coins = m := coins _ _ _

theorem single_coins (m n : ℕ) (k : Kernel) :
    (decode (codeword (once m n k,0))).coins = m := coins _ _ _

theorem header (H : FinitePE.Fits (atDepth p t)) (d : Header J) (x : Query) :
    (decode (generate h a z (input t d x))).coins = (target H a d x).coinCount := by
  rcases x with ⟨⟨_|_,_|_⟩,s,r⟩
  · have e : (decode (generate h a z (input t d ((false,false),s,r)))).coins =
        setupBits p := by
      simp only [input,generate,Variable.generate,Variable.request,Variable.input,
        Variable.setupCall,Bool.false_eq_true,↓reduceIte,single_coins]
    rw [e]
    rcases s with ⟨_|_,_|_⟩ <;> rfl
  · rw [key_call,Scan.coins_eq]
    rcases s with ⟨_|_,_|_⟩ <;> rfl
  · have e : (decode (generate h a z (input t d ((true,false),s,r)))).coins =
        FinitePE.encBits p := by
      simp only [input,generate,Variable.generate,Variable.request,Variable.input,
        Variable.encCallFor,Bool.false_eq_true,↓reduceIte,single_coins]
    rw [e]
    rcases s with ⟨_|_,_|_⟩ <;> rfl
  · have e : (decode (generate h a z (input t d ((true,true),s,r)))).coins =
        0 := by
      simp only [input,generate,Variable.input,Final.generate,↓reduceIte,Scan.coins_eq]
    rw [e]
    rcases s with ⟨_|_,_|_⟩ <;> rfl

theorem implements (H : FinitePE.Fits (atDepth p t)) (d : Header J) (x : Query) :
    Assembler.Implements (generate h a z (input t d x)) (target H a d x) :=
  ⟨header h a z H d x,replay h a z H d x⟩

theorem law (H : FinitePE.Fits (atDepth p t)) (d : Header J) (x : Query) (y : List Bool) :
    let M := Assembler.compile (generate h a z (input t d x))
    let S := target H a d x
    M.run y = S.law y ∧
    ∀ w : List Bool, w.length = M.time →
      FiniteTM.replay M y w = pure (true,S.eval y (w.take S.coinCount)) :=
  (implements h a z H d x).law y

end ExpLUTSaved.Uniform.Depth
