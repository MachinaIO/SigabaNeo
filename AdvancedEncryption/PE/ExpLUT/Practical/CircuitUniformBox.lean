import PE.ExpLUT.Practical.CircuitUniformLink

/-! A finite projection suffices for every read in a subsequent matrix
step, the key target and the decryption phase. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.DecNet
open Compact SigabaNeo.Lattices
variable {p : Params} {S : Type} {G H : Ctx S} {α β : Type}
variable (h : FinitePE.Fits p)

abbrev Box (p : Params) :=
  (Fin (rowsN p) → Fin (cols p) → R p) × (Fin (cols p) → R p)

def pack (A : Pair p) : Box p := (fun i j => A.1 i j,fun j => A.2 j)
def expandBox (v : Box p) : Pair p :=
  (fun i j => if hi : i < rowsN p then if hj : j < cols p then v.1 ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0,
    fun j => if hj : j < cols p then v.2 ⟨j,hj⟩ else 0)

@[simp] theorem restored (v : Box p) : pack (expandBox v) = v := by
  simp [pack,expandBox]

abbrev BoxW (p : Params) : Ctx S → (S → Box p) → Type :=
  Both (Vec (rowsN p) (Vec (cols p) (Narrow p))) (Vec (cols p) (Narrow p))
def boxCode := (((narrow h).vec (cols p)).vec (rowsN p)).pair ((narrow h).vec (cols p))
def boxCost (p : Params) := rowsN p*(cols p*qRead p)+cols p*qRead p
def boxParser : Parser (boxCode h) (BoxW (S := S) p) (boxCost p) :=
  (((parseq h).vec _).vec _).prod ((parseq h).vec _)

def restoreBox {v : S → Box p} (w : BoxW p G v) : Stored p G (fun t => expandBox (v t)) := by
  change BoxW p G (fun t => pack (expandBox (v t)))
  simp only [restored]
  exact w

abbrev Row (p : Params) := Fin p.ell × (Fin p.W → Fin p.w)
abbrev RowW (p : Params) : Ctx S → (S → Row p) → Type :=
  Both Index (Vec p.W Index)
def field (n : ℕ) : Codec (Fin n) :=
  ⟨_,(finCode (n+1)).code.comap Fin.castSucc (fun _ _ e => Fin.ext (congrArg (@Fin.val (n+1)) e))⟩

def fieldParser (hn : 0 < n) :
    Parser (S := S) (field n) Index ((n+1)*modStep (n+1)) := by
  refine ⟨si,fun _ _ w => packed w (n+1),?_⟩
  intro G x a
  change Bits G (n+1) x at a
  obtain ⟨_,l,w⟩ := reduce n hn ((Nat.le_succ n).trans (n+1).lt_two_pow_self.le) a.word.1 a.word.2
  refine ⟨_,l,fun t => ⟨_,Nat.mod_lt (Secret.value 0 (x t)) hn⟩,w,?_⟩
  intro t z e
  change x t = msbBits (n+1) z.val at e
  apply Fin.ext
  simp only [e,← CDT.msb_actual,CDT.value_msb _ z.val (z.isLt.trans (Nat.lt_succ_self n) |>.trans (n+1).lt_two_pow_self),
    Nat.mod_eq_of_lt z.isLt]

def rowCode (p : Params) := (field p.ell).pair ((field p.w).vec p.W)
def rowCost (p : Params) := widthCost p.ell + p.W*widthCost p.w

include h in
def rowParser : Parser (rowCode p) (RowW (S := S) p) (rowCost p) :=
  (fieldParser h.alg.2.2.2.2.2.2.1).prod ((fieldParser h.alg.2.2.2.2.2.2.2.2.1).vec _)

def blank : Row p :=
  (⟨0,h.alg.2.2.2.2.2.2.1⟩,fun _ => ⟨0,h.alg.2.2.2.2.2.2.2.2.1⟩)

/-- The fixed prefix of the two variable-depth input formats. -/
structure View (p : Params) (α : Type) where
  code : Codec α
  pk : α → PK p
  ct : α → CT p
  work : ℕ
  W : ∀ {S : Type}, Ctx S → (S → α) → Type
  parser : ∀ {S : Type}, Parser (S := S) code W work
  pub : ∀ {S : Type} {G : Ctx S} {x : S → α}, W G x → PublicW p G (fun t => pk (x t))
  cipher : ∀ {S : Type} {G : Ctx S} {x : S → α}, W G x → CipherW p G (fun t => ct (x t))

def master : View p (PK p × Trap p) :=
  ⟨masterCode h,Prod.fst,fun _ => 0,pkRead p+p.mBar*(p.tau*qRead p),
   Both (PublicW p) (Vec p.mBar (Vec p.tau (Narrow p))),masterParser h,
   fun v => v.1,fun _ => zeroCT⟩

def cipher : View p (PK p × Key p × CT p) :=
  ⟨decCode h,Prod.fst,fun a => a.2.2,pkRead p+(p.keyLength*qRead p+ctRead p),
   Both (PublicW p) (Both (Vec p.keyLength (Narrow p)) (CipherW p)),decParser h,
   fun v => v.1,fun v => v.2.2⟩

end ExpLUTSaved.Uniform.Depth
