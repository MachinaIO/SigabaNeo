import PE.ExpLUT.Practical.CircuitUniformStatistics
import PE.ExpLUT.Practical.CircuitUniformRequest

/-! Public data are placed immediately above the coin and input cells.
The parameter model is used only in the correctness invariant. In the
executable program each bit is a two-input constant truth table. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Param
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet
open FinitePE
open ExpLUTSaved.EncNet (Frame padded)
open ExpLUTSaved.Uniform.Batch (Mem Bin Kernel Initial exec Ref Test Correct)
variable {α β : Type} {m n u v r : ℕ}

abbrev FrameP (α : Type) (m n : ℕ) := α × Frame m n
abbrev Pins (α : Type) (v : ℕ) := α → Fin v → Bool

def source (w : Pins α v) (i : ℕ) (t : FrameP α m n) : Bool :=
  if i < m+n+1 then (EncNet.initial m n).signal i t.2
  else if l : i-(m+n+1) < v then w t.1 ⟨_,l⟩ else false

def init (m n : ℕ) (w : Pins α v) : Ctx (FrameP α m n) :=
  ⟨width m n v,fun i a => source w i = a,source w,fun _ _ e => e⟩

variable (w : Pins α v)

def pins (i : Fin v) : Known (init m n w) (fun t => w t.1 i) := by
  refine ⟨.cell (m+n+1+i.val),by change _ < m+n+1+v; omega,?_⟩
  change source w _ = _
  funext t
  simp [source,show ¬ m+n+1+i.val < m+n+1 by omega]

def coins : Bus (init m n w) m (fun t => t.2.1.val) := by
  refine ⟨fun t => t.2.1.property,fun i l => ⟨.cell i,by change _ < m+n+1+v; omega,?_⟩⟩
  change source w i = _
  funext t
  simp [source,show i < m+n+1 by omega,EncNet.initial,l]

open ExpLUTSaved.Uniform.EncNet (Parser verifyCost)
def parse {c : Codec β} {U : Ctx (FrameP α m c.bits) → (FrameP α m c.bits → β) → Type}
    (h : Parser c U u) :
    Build (init m c.bits w) (u+verifyCost c.bits) U (fun t => c.get t.2.2.val) := by
  have f : Known (init m c.bits w) (fun t => decide (t.2.2.val.length = c.bits)) := by
    refine ⟨.cell (m+c.bits),by change _ < m+c.bits+1+v; omega,?_⟩
    change source w _ = _
    funext t
    simp [source,EncNet.initial]
  apply h.checked (x := fun t => padded t.2) _ f
  · intro t ht
    apply List.ext_getElem
    · simp [padded,ht]
    · intro i hi hj
      simp [padded,List.getElem?_eq_getElem hj]
  · refine ⟨by simp [padded],?_⟩
    intro i hi
    refine ⟨.cell (m+i),by change _ < m+c.bits+1+v; omega,?_⟩
    change source w _ = _
    funext t
    simp [source,EncNet.initial,padded,hi,show m+i < m+c.bits+1 by omega]

def constant (i : ℕ) (b : Bool) : Bin := ⟨0,0,Recipe.table (fun _ _ => b),i⟩
def load (z : ℕ) (bs : List Bool) := bs.zipIdx z |>.map (fun x => constant x.2 x.1)

theorem set (s : Mem) (i : ℕ) (b : Bool) : Bin.run s (constant i b) = Function.update s i b := by
  simp [Bin.run,constant]

theorem untouched (s : Mem) (i z : ℕ) (l : i < z) (bs : List Bool) :
    exec (load z bs) s i = s i := by
  induction bs generalizing z s with
  | nil => rfl
  | cons b bs ih =>
    rw [load,List.zipIdx_cons,List.map_cons,Batch.exec_cons,←load,ih _ _ (by omega),set]
    exact Function.update_of_ne l.ne _ _

theorem loaded (s : Mem) (z : ℕ) (bs : List Bool) (i : ℕ) (l : i < bs.length) :
    exec (load z bs) s (z+i) = bs[i] := by
  induction bs generalizing i s z with
  | nil => simp at l
  | cons b bs ih =>
    rw [load,List.zipIdx_cons,List.map_cons,Batch.exec_cons,←load]
    cases i with
    | zero => rw [Nat.add_zero,untouched _ _ _ (by omega),set]; simp
    | succ i =>
      rw [show z+i.succ=z+1+i by omega,ih _ _ _ (by simpa using l)]
      rfl

def bits (d : α) := List.ofFn (w d)

theorem ready (t : FrameP α m n) {s : Mem} (l : Initial m n t.2.2.val t.2.1.val s)
    (i : ℕ) (e : i < (init m n w).len) :
    exec (load (m+n+1) (bits w t.1)) s i = source w i t := by
  change i < m+n+1+v at e
  unfold source
  split
  · rename_i h
    rw [untouched s i _ h]
    simp only [EncNet.initial]
    split
    · exact l.coins _ (by assumption)
    split
    · conv => lhs; rw [show i = m+(i-m) by omega]
      exact l.inputs _ (by omega)
    · rw [show i=m+n by omega]; exact l.check
  · rename_i h
    have d : i-(m+n+1) < v := by omega
    rw [dite_eq_left d]
    conv => lhs; rw [show i = m+n+1+(i-(m+n+1)) by omega]
    rw [loaded _ _ _ _ (by simpa [bits])]
    simp [bits]

end ExpLUTSaved.Uniform.Param
